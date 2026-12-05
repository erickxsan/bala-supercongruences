import AperyTowerTransport

namespace AperyIterate
open PowerSeries Finset AperyDiagonal AperyExpTransport AperyTowerTransport OeisA363986Part23
open scoped PowerSeries

/-- The closed coefficient formula for the positive iterates. -/
noncomputable def c (s : Bool) (m n : ℕ) : ℚ := coeff n (series s (m*n)) / m

private theorem raised (s : Bool) (M j : ℕ) : series s M^j=series s (j*M) := by
  induction j with
  | zero =>
    rw [pow_zero]
    have hA : exponent s (0*M)=0 := by ext i; simp [exponent]
    rw [series,hA]
    simp [subst_zero_eq_C_constantCoeff]
  | succ j ih =>
    rw [pow_succ,ih]
    change E (exponent s (j*M))*E (exponent s M)=E _
    rw [← E_add _ _ (by simp [exponent]) (by simp [exponent])]
    congr 1
    ext i
    simp only [map_add,exponent,coeff_mk,Nat.succ_mul,Nat.cast_add]
    ring

theorem coefficient_formula (s : Bool) (m n : ℕ) :
    c s m n = coeff n (series s 1 ^ (m*n)) / m := by simp [c, raised]

/-- Logarithmic differentiation cancels both n and m before testing integrality. -/
theorem c_integer (s : Bool) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ((c s m n).num : ℚ) = c s m n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let z : ℤ := ∑ i ∈ range (k+1), (input s (i+1):ℤ)*(coeff (k-i) (series s (m*(k+1)))).num
  have hz : (z : ℚ) = c s m (k+1) := by
    have recurrence_eq := recurrence s (m*(k+1)) k
    have hc (i : ℕ) : ((coeff i (series s (m*(k+1)))).num : ℚ) = coeff i (series s (m*(k+1))) := by
      simpa [denominator_one] using Rat.num_div_den (coeff i (series s (m*(k+1))))
    dsimp only [z,c]
    push_cast
    simp only [hc]
    rw [eq_div_iff (by positivity)]
    apply mul_right_cancel₀ (show (k+1:ℚ)≠0 by positivity)
    rw [recurrence_eq]
    push_cast
    simp only [sum_mul]
    apply sum_congr rfl
    intro i hi
    ring
  rw [← hz]
  simp

private theorem difference (s : Bool) (p M K : ℕ) (hp : p≠0) :
    coeff (p*K) (series s (p*M))-coeff K (series s M) =
    coeff (p*K) (expand p hp (series s M)*(E (delta s p M hp)-1)) := by
  have he (t : ℕ) : (exponent s t).constantCoeff=0 := by simp [exponent]
  have hd : (delta s p M hp).constantCoeff=0 := by simp [delta,he]
  have eexp : expand p hp (series s M)=E (expand p hp (exponent s M)) := by
    exact expand_subst p hp (HasSubst.of_constantCoeff_zero (he M)) (PowerSeries.exp ℚ)
  have es : series s (p*M)=expand p hp (series s M)*E (delta s p M hp) := by
    rw [eexp,← E_add _ _ (by simp [he]) hd]
    simp only [delta,add_sub_cancel,series,E]
  rw [mul_sub,mul_one,← es,map_sub,coeff_expand_mul]

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem cart_scale (c : ℚ) (f : ℚ⟦X⟧) :
    cart p (C c*f)=C c*cart p f := by ext k; simp [cart,coeff_C_mul]

omit [Fact p.Prime] in
private theorem scale_delta (s : Bool) (M : ℕ) (pn : p≠0) :
    delta s p M pn = C (M:ℚ)*delta s p 1 pn := by
  ext k
  rw [coeff_C_mul]
  by_cases hk : p∣k
  · obtain ⟨j,rfl⟩ := hk
    rw [delta_on_multiples,delta_on_multiples]
    push_cast
    ring
  · rw [delta_on_units _ _ _ _ _ hk,delta_on_units _ _ _ _ _ hk]
    push_cast
    ring

omit [Fact p.Prime] in
private theorem cart_linear (s : Bool) (pn : p≠0) :
    cart p (delta s p 1 pn) = theta (primitive p s) := by
  ext k
  simp only [cart,coeff_mk,delta_split s 1 pn,map_add,coeff_C_mul,coeff_expand_mul,
    Nat.cast_one,map_one,one_mul,unitLog,dvd_mul_right,if_true,mul_zero,zero_add]

private theorem delta_bound (hp : 7≤p) (s : Bool) (pn : p≠0) :
    bounded p 1 (delta s p 1 pn) := by
    rw [delta_split s 1 pn]
    apply bounded_add
    · simpa only [Nat.cast_one,mul_one,pow_one] using
        scale_series (AperyBernoulli.prime_power (p:=p) 1)
          (fun k => rep_integral (unitLog_rep s k))
    · intro k
      by_cases hk : p∣k
      · obtain ⟨j,rfl⟩ := hk
        simp only [Nat.cast_one,map_one,one_mul,coeff_expand_mul,coeff_theta]
        exact pDvdRat_mul (pDvdRat_of_int_zero p (j:ℤ))
          (pDvdRat_mono (show 1 ≤ 3+padicValNat p j by omega) (primitive_bound hp s j))
      · rw [coeff_expand_of_not_dvd _ _ _ hk]; exact pDvdRat_zero _ _

/-- In the normalization of the tower modules, primitive and obstruction
already include the factor p². -/
noncomputable def iterateObstruction (p : ℕ) (pn : p≠0) (s : Bool) (m : ℕ) : ℚ⟦X⟧ :=
  primitive p s + C (m:ℚ)*(obstruction p pn s - primitive p s)

theorem cubic_transport_iterate (hp : 7≤p) (s : Bool) {m : ℕ} (hm : 0 < m)
    (M a : ℕ) (hM : p^a∣M) :
    pDvdRat p (3*(a+1)) (c s m (p*M)-c s m M -
      (M:ℚ)^2 * coeff M (series s (m*M)*iterateObstruction p (Fact.out : p.Prime).ne_zero s m)) := by
  let pn := (Fact.out : p.Prime).ne_zero
  let v := padicValNat p m
  let D := delta s p 1 pn
  let A := series s (m*M)
  let d := delta s p (m*M) pn
  let H := primitive p s
  let B := inputSeries s
  let S := C (1/2:ℚ)*cart p (D^2)
  have fac : d=C ((m*M:ℕ):ℚ)*D := scale_delta s _ pn
  have dv : p^(v+a) ∣ m*M := by
    rw [pow_add]
    exact Nat.mul_dvd_mul pow_padicValNat_dvd hM
  have mass := pDvdRat_of_int ((m*M:ℕ):ℤ) (show (p:ℤ)^(v+a)∣((m*M:ℕ):ℤ) by exact_mod_cast dv)
  have bd : bounded p (v+a+1) d := fac ▸ scale_series mass (delta_bound hp s pn)
  have tail := exp_tail hp (by omega : 1≤v+a+1) d (by simp [d,delta,exponent]) bd
  have rem := on_expanded pn M A _ _ (integral_at_prime (p:=p) s (m*M) (AperyGauss.gauss_input s))
    (fun j => tail (p*j))
  have divided := pDvdRat_div_nat (Fact.out : p.Prime) hm (le_refl v)
    (show v ≤ 3*(v+a+1) by omega) rem
  have precise := pDvdRat_mono (show 3*(a+1) ≤ 3*(v+a+1)-v by omega) divided
  have integ := congrArg (coeff M) (theta_mul A H)
  rw [coeff_theta,map_add,show theta A=C ((m*M:ℕ):ℚ)*B*A from theta_series s (m*M),
    show C ((m*M:ℕ):ℚ)*B*A*H=C ((m*M:ℕ):ℚ)*(A*(B*H)) by ring,coeff_C_mul] at integ
  have lin : coeff (p*M) (expand p pn A*d) =
      ((m*M:ℕ):ℚ) * ((M:ℚ)*coeff M (A*H)-((m*M:ℕ):ℚ)*coeff M (A*(B*H))) := by
    rw [cart_product,fac,cart_scale,show cart p D=theta H from cart_linear s pn,
      show A*(C ((m*M:ℕ):ℚ)*theta H)=C ((m*M:ℕ):ℚ)*(A*theta H) by ring,coeff_C_mul]
    congr 1
    linarith only [integ]
  have quad : coeff (p*M) (expand p pn A*(C (1/2:ℚ)*d^2)) =
      ((m*M:ℕ):ℚ)^2 * coeff M (A*S) := by
    rw [cart_product,fac,mul_pow,← map_pow,cart_scale,cart_scale,
      show A*(C (1/2:ℚ)*(C (((m*M:ℕ):ℚ)^2)*cart p (D^2))) =
        C (((m*M:ℕ):ℚ)^2)*(A*S) by dsimp only [S]; ring,coeff_C_mul]
  have obs : A*iterateObstruction p pn s m =
      A*H + C (m:ℚ)*(A*S-A*(B*H)) := by
    dsimp only [iterateObstruction,obstruction,H,B,S,D]
    ring
  have diff := difference s p (m*M) M pn
  rw [show p*(m*M)=m*(p*M) by ring] at diff
  change _ = coeff (p*M) (expand p pn A*(E d-1)) at diff
  convert precise using 1
  change coeff (p*M) (series s (m*(p*M)))/m - coeff M A/m -
    (M:ℚ)^2*coeff M (A*iterateObstruction p pn s m) =
    coeff (p*M) (expand p pn A*(E d-(1+d+C (1/2:ℚ)*d^2)))/m
  rw [← sub_div,diff,obs,show E d-(1+d+C (1/2:ℚ)*d^2)=(E d-1)-d-C (1/2:ℚ)*d^2 by ring]
  simp only [mul_sub,map_sub,map_add,coeff_C_mul,lin,quad,Nat.cast_mul]
  field_simp
  ring

#print axioms cubic_transport_iterate

end AperyIterate
