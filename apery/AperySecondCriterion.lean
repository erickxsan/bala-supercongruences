import AperyPrimitive

namespace AperyExpTransport
open PowerSeries AperyDiagonal OeisA363986Part23
open scoped PowerSeries

noncomputable def obstruction2 (p : ℕ) (s : Bool) : ℚ⟦X⟧ :=
  (1-inputSeries s)*primitive p s + C ((p:ℚ)^2/2)*cart p (unitLog p s^2)

private theorem cart_C (p : ℕ) (c : ℚ) (f : ℚ⟦X⟧) :
    cart p (C c*f)=C c*cart p f := by ext j; simp [cart,coeff_C_mul]

private theorem principal (s : Bool) (p M : ℕ) (pn : p≠0) :
    let T := C ((p:ℚ)*M)*unitLog p s
    let G := expand p pn (C (M:ℚ)*theta (primitive p s))
    coeff (p*M) (expand p pn (series s M)*(T+G+C (1/2:ℚ)*T^2)) =
      (M:ℚ)^2*coeff M (series s M*obstruction2 p s) := by
  intro T G
  let A := series s M
  let H := primitive p s
  let L := unitLog p s
  have t0 : cart p T=0 := by ext k; simp only [cart,T,coeff_mk,coeff_C_mul,unitLog,dvd_mul_right,if_true,mul_zero,map_zero]
  have hT : coeff (p*M) (expand p pn A*T)=0 := by rw [cart_product,t0,mul_zero,map_zero]
  have hG : coeff (p*M) (expand p pn A*G) =
      (M:ℚ)^2*coeff M (A*((1-inputSeries s)*H)) := by
    dsimp only [G]
    rw [← map_mul,coeff_expand_mul,show A*(C (M:ℚ)*theta (primitive p s))=C (M:ℚ)*(A*theta H) by ring,
      coeff_C_mul,integrate_coefficient]
    ring
  have hQ : coeff (p*M) (expand p pn A*(C (1/2:ℚ)*T^2)) =
      (M:ℚ)^2*coeff M (A*(C ((p:ℚ)^2/2)*cart p (L^2))) := by
    rw [cart_product,show T^2=C (((p:ℚ)*M)^2)*L^2 by simp [T,L,mul_pow],cart_C,cart_C]
    rw [show A*(C (1/2:ℚ)*(C (((p:ℚ)*M)^2)*cart p (L^2)))=
      C (1/2:ℚ)*(C (((p:ℚ)*M)^2)*(A*cart p (L^2))) by ring,
      show A*(C ((p:ℚ)^2/2)*cart p (L^2))=C ((p:ℚ)^2/2)*(A*cart p (L^2)) by ring]
    simp only [coeff_C_mul]; ring
  change coeff (p*M) (expand p pn A*(T+G+C (1/2:ℚ)*T^2))=_
  rw [mul_add,mul_add,map_add,map_add,hT,hG,hQ,zero_add]
  simp only [obstruction2,mul_add,map_add]
  dsimp only [A,H,L]

variable {p : ℕ} [Fact p.Prime]

theorem quadratic_transport (hp : 7≤p) (s : Bool) (M a : ℕ) (hm : p^a∣M) :
    pDvdRat p (min (3*(a+1)) (2*a+4)) (u s (p*M)-u s M -
      (M:ℚ)^2*coeff M (series s M*obstruction2 p s)) := by
  let pn := (Fact.out : p.Prime).ne_zero
  let T := C ((p:ℚ)*M)*unitLog p s
  let G := expand p pn (C (M:ℚ)*theta (primitive p s))
  let d := delta s p M pn
  have eq : d=T+G := delta_split s M pn
  have hM := pDvdRat_of_int (M:ℤ) (show (p:ℤ)^a∣(M:ℤ) by exact_mod_cast hm)
  have hN : pDvdRat p (a+1) ((p:ℚ)*M) := by
    have hh := pDvdRat_mul hM (pDvdRat_of_int (p:ℤ) (show (p:ℤ)^1∣(p:ℤ) by simp))
    simpa [mul_comm] using hh
  have hT : bounded p (a+1) T := by
    simpa only [Nat.add_zero] using scale_series hN (fun k => rep_integral (unitLog_rep s k))
  have hG : bounded p (a+3) G := by
    intro k
    by_cases hk : p∣k
    · obtain ⟨i,rfl⟩ := hk
      rw [show coeff (p*i) G= (M:ℚ)*((i:ℚ)*coeff i (primitive p s)) by simp only [G,coeff_expand_mul,coeff_C_mul,coeff_theta]]
      exact pDvdRat_mul hM (pDvdRat_mul (pDvdRat_of_int_zero _ (i:ℤ)) (pDvdRat_mono (show 3≤3+padicValNat p i by omega) (primitive_bound hp s i)))
    · dsimp only [G]
      rw [coeff_expand_of_not_dvd _ _ _ hk]; exact pDvdRat_zero _ _
  have hd : bounded p (a+1) d := eq ▸ bounded_add hT (relax (by omega) hG)
  have tail := exp_tail hp (by omega : 1≤a+1) d (by simp [d,delta,exponent]) hd
  have half : pDvdRat p 0 (1/2:ℚ) := ⟨1,2,by decide,
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)),by norm_num⟩
  let e := min (3*(a+1)) (2*a+4)
  have rest : bounded p e (C (1/2:ℚ)*(G*(d+T))) := by
    exact relax (by dsimp [e]; omega) (scale_series half (product_bound hG (bounded_add hd hT)))
  have err : bounded p e (E d-1-(T+G+C (1/2:ℚ)*T^2)) := by
    have al : E d-1-(T+G+C (1/2:ℚ)*T^2)=
        (E d-(1+d+C (1/2:ℚ)*d^2))+C (1/2:ℚ)*(G*(d+T)) := by rw [eq]; ring
    rw [al]; exact bounded_add (relax (min_le_left ..) tail) rest
  have integ := integral_at_prime (p:=p) s M (AperyGauss.gauss_input s)
  have hh := on_expanded pn M _ _ e integ (fun j => err (p*j))
  change pDvdRat p e (u s (p*M)-u s M - _)
  rw [diagonal_difference s p M pn,← principal s p M pn,← map_sub,← mul_sub]
  exact hh

theorem obstruction2_bound (hp : 7≤p) (s : Bool) : bounded p 3 (obstruction2 p s) := by
  have hl : bounded p 0 (1-inputSeries s) := by
    intro k
    by_cases hk : k=0
    · simp [hk,inputSeries]; exact pDvdRat_of_int_zero p 1
    · simp [inputSeries,hk,coeff_one]
      exact pDvdRat_neg (pDvdRat_of_int_zero p (input s k:ℤ))
  have hH : bounded p 3 (primitive p s) := fun k => pDvdRat_mono (by omega) (primitive_bound hp s k)
  have half : pDvdRat p 0 (1/2:ℚ) := ⟨1,2,by decide,
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)),by norm_num⟩
  have scalar : pDvdRat p 2 ((p:ℚ)^2/2) := by
    have h := pDvdRat_mul (pDvdRat_of_int ((p:ℤ)^2) (dvd_refl _)) half
    simpa [div_eq_mul_inv] using h
  have hsq : bounded p 1 (cart p (unitLog p s^2)) := fun j => by simpa [cart] using square_local_digit hp s j
  exact bounded_add (product_bound hl hH) (scale_series scalar hsq)

theorem first_extra_digit (hp : 7≤p) (s : Bool) (M a : ℕ) (hm : p^a∣M) :
    pDvdRat p (2*a+3) (u s (p*M)-u s M) := by
  have x := quadratic_transport hp s M a hm
  have y := product_bound (integral_at_prime (p:=p) s M (AperyGauss.gauss_input s)) (obstruction2_bound hp s) M
  have z := pDvdRat_mul (pDvdRat_pow (pDvdRat_of_int (M:ℤ) (show (p:ℤ)^a∣(M:ℤ) by exact_mod_cast hm)) 2) y
  have h := pDvdRat_add (pDvdRat_mono (show 2*a+3 ≤ min (3*(a+1)) (2*a+4) by omega) x) z
  simpa using h

#print axioms quadratic_transport
#print axioms first_extra_digit
end AperyExpTransport

