import AperyLiftGamma
import Mathlib.Algebra.Polynomial.Taylor

namespace AperyLiftGamma
open Finset AperyBernoulli OeisA363986Part23 Polynomial
variable {p : ℕ} [Fact p.Prime]

private theorem half_integral (hp : 7≤p) : pDvdRat p 0 (2:ℚ)⁻¹ :=
  pDvdRat_inv_nat (d:=2) (by decide) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))

theorem odd_one (hp : 7≤p) : pDvdRat p 2 (powerSum 1 (p-1)) := by
  have a := pDvdRat_mono (by decide : 2≤3) (reflect_one hp)
  have b := pDvdRat_mul (prime_power (p:=p) 1) (harmonic_vanish (p:=p) 2 (by decide) (by omega))
  convert pDvdRat_mul (half_integral hp) (pDvdRat_sub a b) using 1 <;> ring

theorem odd_three (hp : 7≤p) : pDvdRat p 2 (powerSum 3 (p-1)) := by
  let m := p-1
  have term (j : ℕ) (hj : j∈range m) :
      pDvdRat p 2 ((invAt (m-1-j))^3+(invAt j)^3+3*(p:ℚ)*(invAt j)^4) := by
    have ij := mem_range.mp hj
    have ja : j+1<p := by dsimp [m] at *; omega
    have jb : m-1-j+1<p := by dsimp [m]; omega
    let a := invAt j
    let b := invAt (m-1-j)
    have ai := inv_integral j ja
    have bi := inv_integral (m-1-j) jb
    have eq : ((m-1-j+1:ℕ):ℚ)+((j+1:ℕ):ℚ) = p := by
      exact_mod_cast (show m-1-j+1+(j+1)=p by dsimp [m] at *; omega)
    have ab : a+b=(p:ℚ)*a*b := by
      dsimp only [a,b,invAt]
      push_cast at eq
      field_simp
      linarith
    have aux : b^3+a^3+3*(p:ℚ)*a^4 = ((p:ℚ)*a*b)^3 + 3*(p:ℚ)^2*a^3*b*(a-b) := by
      calc
        _ = (a+b)^3-3*a*b*(a+b)+3*(p:ℚ)*a^4 := by ring
        _ = ((p:ℚ)*a*b)^3+3*(p:ℚ)*a^2*(a-b)*(a+b) := by
          conv_lhs => rw [ab]
          ring
        _ = _ := by rw [ab]; ring
    change pDvdRat p 2 (b^3+a^3+3*(p:ℚ)*a^4)
    rw [aux]
    apply pDvdRat_add
    · exact pDvdRat_mono (by decide : 2≤1*3) (pDvdRat_pow
        (pDvdRat_mul (pDvdRat_mul (by simpa using prime_power (p:=p) 1) ai) bi) 3)
    · exact pDvdRat_mul (pDvdRat_mul (pDvdRat_mul (pDvdRat_mul
        (pDvdRat_of_int_zero p 3) (prime_power 2)) (pDvdRat_pow ai 3)) bi) (pDvdRat_sub ai bi)
  have all := pDvdRat_sum term
  simp only [sum_add_distrib,←mul_sum] at all
  rw [sum_range_reflect (fun j => (invAt j)^3)] at all
  have h4 := pDvdRat_mul (pDvdRat_mul (pDvdRat_of_int_zero p 3) (prime_power (p:=p) 1))
    (harmonic_vanish (p:=p) 4 (by decide) (by omega))
  convert pDvdRat_mul (half_integral hp) (pDvdRat_sub all h4) using 1
  dsimp only [m,powerSum]; push_cast; ring

/-- All coefficients through degree four are unchanged after the shift by p,
at the precision required for the endpoint factorials. -/
theorem shifted_gamma (hp : 7≤p) {k : ℕ} (hk : k<5) :
    pDvdRat p 2 ((taylor (p:ℚ) (gammaPoly (p-1))).coeff k - elem (p-1) k) := by
  let f := hasseDeriv k (gammaPoly (p-1))
  have ev := eval_eq_sum_range' (p:=f) (n:=f.natDegree+2) (by omega) (p:ℚ)
  rw [sum_range_succ',sum_range_succ'] at ev
  rw [taylor_coeff]
  change pDvdRat p 2 (f.eval (p:ℚ) - elem (p-1) k)
  rw [ev]
  have val (i : ℕ) : f.coeff i = ((i+k).choose k:ℚ)*elem (p-1) (i+k) := hasseDeriv_coeff ..
  simp only [val,zero_add,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,mul_one,pow_one]
  have first := pDvdRat_mul (pDvdRat_mul (pDvdRat_of_int_zero p ((1+k).choose k))
    (elem_vanish hp hk)) (prime_power (p:=p) 1)
  have rest := pDvdRat_sum (s:=range f.natDegree) (fun i _ =>
    pDvdRat_mul (pDvdRat_mul (pDvdRat_of_int_zero p ((i+1+1+k).choose k))
      (elem_integral (p-1) (i+1+1+k) (by omega : p-1<p)))
      (pDvdRat_mono (show 2 ≤ (i + 1 + 1 : ℕ) by omega) (prime_power (p:=p) (i+1+1))))
  convert pDvdRat_add rest first using 1
  simp only [Int.cast_natCast,pow_one,add_sub_cancel_right,Nat.add_comm 1 k]

#print axioms odd_three
#print axioms shifted_gamma
end AperyLiftGamma
