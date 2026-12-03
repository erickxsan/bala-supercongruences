import AperyDwork

namespace AperyExpTransport
open PowerSeries OeisA363986Part23 AperyDiagonal
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime]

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

theorem exp_linear_all (d : ℚ⟦X⟧) (h0 : d.constantCoeff=0) (hd : bounded p 1 d) :
    bounded p 1 (E d-1) := by
  intro n
  let t (j : ℕ) := coeff n (d^j)/(j.factorial : ℚ)
  have hh : coeff n (E d) = ∑ j ∈ Finset.range (1+n), t j := by
    rw [E,coeff_subst' (HasSubst.of_constantCoeff_zero h0)]
    simp only [coeff_exp,smul_eq_mul,one_div]
    change (∑ᶠ (j : ℕ), (j.factorial : ℚ)⁻¹ * coeff n (d^j)) = _
    rw [finsum_eq_sum_of_support_subset _ (s:=Finset.range (1+n))]
    · apply Finset.sum_congr rfl; intro j _; dsimp [t]; ring
    · intro j hj
      by_contra h
      have hjn : n<j := by
        have h' : ¬j<1+n := fun he => h (Finset.mem_range.mpr he)
        omega
      have hz := (X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr h0) j)) n hjn
      exact hj (by dsimp only; rw [hz,mul_zero])
  rw [map_sub,hh,Finset.sum_range_add]
  have ini : ∑ i ∈ Finset.range 1, t i = coeff n 1 := by simp [t]
  rw [ini,add_sub_cancel_left]
  apply pDvdRat_sum
  intro i _
  have cost := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (show 1+i≠0 by omega)
  have ple := (Fact.out : p.Prime).two_le
  have le' : padicValNat p (1+i).factorial ≤ (p-1)*padicValNat p (1+i).factorial :=
    Nat.le_mul_of_pos_left _ (by omega)
  have h := pDvdRat_div_nat (Fact.out : p.Prime) (Nat.factorial_pos (1+i))
    (show padicValNat p (1+i).factorial ≤ i by omega) (show i ≤ (1+i)*1 by omega) (pow_bound hd (1+i) n)
  simpa [t] using h

theorem integral_at_prime (s : Bool) (M : ℕ)
    (hint : ∀ k : ℕ, pDvdRat p 1 (((input s (p*k) : ℚ)-input s k)/k)) :
    bounded p 0 (series s M) := by
  have pn := (Fact.out : p.Prime).ne_zero
  let d := delta s p M pn
  have h0 : d.constantCoeff=0 := by simp [d,delta,exponent]
  have hd : bounded p 1 d := by
    intro k
    by_cases hk : p∣k
    · obtain ⟨j,rfl⟩ := hk
      dsimp only [d]; rw [delta_on_multiples,mul_div_assoc]
      exact pDvdRat_mul (pDvdRat_of_int_zero _ (M:ℤ)) (hint j)
    · have eq := delta_on_units s p M k pn hk
      rw [show coeff k d=((p*M : ℕ):ℚ)*input s k/k from eq]
      have hc : p.Coprime k := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hk
      exact ⟨M*input s k,k,Nat.pos_of_ne_zero (fun e => hk (by simp [e])),hc,by push_cast; ring⟩
  let A := series s M
  apply dwork_integral (p:=p) A (E d-1) (origin s M)
  · intro n
    exact exp_linear_all d h0 hd n
  · dsimp only [A]
    rw [raised,mul_sub,mul_one]
    apply congrArg (· - expand p pn (series s M))
    have eexp : expand p pn (series s M)=E (expand p pn (exponent s M)) :=
      expand_subst p pn (HasSubst.of_constantCoeff_zero (show (exponent s M).constantCoeff=0 by simp [exponent])) _
    rw [eexp,← E_add _ _ (by simp [exponent]) h0]
    simp only [d,delta,add_sub_cancel,series,E]

theorem integral_from_input (_hp : 7 ≤ p) (s : Bool) (M : ℕ)
    (hint : ∀ k : ℕ, pDvdRat p 1 (((input s (p*k) : ℚ)-input s k)/k)) :
    bounded p 0 (series s M) := integral_at_prime s M hint

theorem height_one_reduction (hp : 7≤p) (s : Bool) (M : ℕ)
    (hInput : ∀ k : ℕ, pDvdRat p 3 (((input s (p*k) : ℚ)-input s k)/k)) :
    pDvdRat p 3 (u s (p*M)-u s M) :=
  height_one_of_input hp s M (integral_from_input hp s M (fun k => pDvdRat_mono (by decide : 1≤3) (hInput k))) hInput

#print axioms height_one_reduction
end AperyExpTransport
