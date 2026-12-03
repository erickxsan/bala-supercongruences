import AperyScaledRows

namespace AperyBernoulli
open OeisA363986Part23
variable {p : ℕ} [Fact p.Prime]

/-- The first two coefficients of a local expansion, with the integral representatives explicit. -/
structure Expansion (p : ℕ) (u a b : ℚ) : Prop where
  base : pDvdRat p 0 a
  slope : pDvdRat p 0 b
  error : pDvdRat p 2 (u-(a+p*b))

namespace Expansion
theorem const {a : ℚ} (h : pDvdRat p 0 a) : Expansion p a a 0 :=
  ⟨h,pDvdRat_zero p 0,by simp [pDvdRat_zero]⟩

theorem mul {u a b v c d : ℚ} (h : Expansion p u a b) (g : Expansion p v c d) :
    Expansion p (u*v) (a*c) (a*d+b*c) := by
  have pi := pDvdRat_of_int_zero p (p:ℤ)
  have ac := pDvdRat_add h.base (pDvdRat_mul pi h.slope)
  have vi : pDvdRat p 0 v := by
    simpa using pDvdRat_add (pDvdRat_mono (by decide : 0≤2) g.error)
      (pDvdRat_add g.base (pDvdRat_mul pi g.slope))
  refine ⟨pDvdRat_mul h.base g.base,pDvdRat_add (pDvdRat_mul h.base g.slope) (pDvdRat_mul h.slope g.base),?_⟩
  have x := pDvdRat_mul h.error vi
  have y := pDvdRat_mul ac g.error
  have z := pDvdRat_mul (prime_power (p:=p) 2) (pDvdRat_mul h.slope g.slope)
  convert pDvdRat_add (pDvdRat_add x y) z using 1 <;> push_cast <;> ring
end Expansion

theorem shifted_inverse (t i : ℕ) (hi : i+1<p) :
    Expansion p ((p*t+(i+1):ℕ):ℚ)⁻¹ (invAt i) (-(t:ℚ)*(invAt i)^2) := by
  let a := invAt i
  let k := p*t+(i+1)
  have nk : ¬p∣k := fun e => Nat.not_dvd_of_pos_of_lt (by omega) hi
    ((Nat.dvd_add_iff_right (dvd_mul_right p t)).mpr e)
  have kpos : 0<k := by dsimp [k]; omega
  have u := pDvdRat_inv_nat kpos ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr nk)
  have ii := inv_integral i hi
  have Ti := pDvdRat_of_int_zero p (t:ℤ)
  refine ⟨ii,pDvdRat_mul (pDvdRat_neg Ti) (pDvdRat_pow ii 2),?_⟩
  have h := pDvdRat_mul (prime_power (p:=p) 2) (pDvdRat_mul (pDvdRat_pow Ti 2) (pDvdRat_mul (pDvdRat_pow ii 2) u))
  convert h using 1
  dsimp [invAt,k]; push_cast
  have hj : (i+1:ℚ)≠0 := by positivity
  have hk : (p:ℚ)*t+(i+1)≠0 := by positivity
  field_simp; ring

theorem prefix_expansion (x : ℤ) (t j : ℕ) (hj : j<p) :
    Expansion p (prefixRatio p x t j) 1 (x*powerSum 1 j) := by
  have one : pDvdRat p 0 (1:ℚ) := pDvdRat_of_int_zero p 1
  induction j with
  | zero => simpa [prefixRatio,blockProduct,powerSum] using (Expansion.const one)
  | succ j ih =>
    let k := p*t+(j+1)
    have inv := shifted_inverse t j hj
    have xi := pDvdRat_of_int_zero p x
    have single : Expansion p (1+(x:ℚ)*p/(k:ℚ)) 1 (x*invAt j) := by
      refine ⟨one,pDvdRat_mul xi inv.base,?_⟩
      have c := pDvdRat_mul (pDvdRat_mul (prime_power (p:=p) 1) xi) (pDvdRat_mono (by decide : 1≤2) inv.error)
      have e := pDvdRat_mul (prime_power (p:=p) 2) (pDvdRat_mul xi inv.slope)
      convert pDvdRat_add c e using 1
      dsimp only [k]; simp only [div_eq_mul_inv,pow_one]; ring
    convert single.mul (ih (by omega)) using 1
    · exact prefix_step x t j
    · ring
    · rw [power_succ,pow_one]; ring

theorem multiplier_expansion (hp : 7≤p) (x : ℤ) (t : ℕ) :
    Expansion p (multiplier p x t) 1 0 := by
  have f := multiplier_digit hp x t
  have u := pDvdRat_mul (correction_bound hp) (pDvdRat_of_int_zero p (x*t*(t+x)))
  refine ⟨pDvdRat_of_int_zero p 1,pDvdRat_zero p 0,?_⟩
  convert pDvdRat_sub (pDvdRat_mono (by decide : 2≤4) f) (pDvdRat_mono (by decide : 2≤3) u) using 1
  push_cast; ring

theorem unit_expansion (hp : 7≤p) (x : ℤ) (t j : ℕ) (hj : j<p) :
    Expansion p (prefixRatio p x t j*multiplier p x t) 1 (x*powerSum 1 j) := by
  simpa using (prefix_expansion x t j hj).mul (multiplier_expansion hp x t)

#print axioms unit_expansion
end AperyBernoulli

