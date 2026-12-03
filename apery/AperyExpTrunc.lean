import Arithmetic
import AperyExpTransport

namespace AperyExpTransport
open OeisA363986Part23 PowerSeries
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime]

def bounded (p r : ℕ) (f : ℚ⟦X⟧) : Prop := ∀ n, pDvdRat p r (coeff n f)

theorem product_bound {p a b : ℕ} {f g : ℚ⟦X⟧} (hf : bounded p a f) (hg : bounded p b g) :
    bounded p (a+b) (f*g) := by
  intro n
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact pDvdRat_sum (fun i _ => pDvdRat_mul (hf i) (hg (n-i)))

theorem pow_bound {p r : ℕ} {f : ℚ⟦X⟧} (hf : bounded p r f) (j : ℕ) :
    bounded p (j*r) (f^j) := by
  induction j with
  | zero =>
    intro n
    rw [zero_mul,pow_zero,coeff_one]
    split_ifs <;> first | exact pDvdRat_zero _ _ | exact pDvdRat_of_int_zero _ 1
  | succ j ih => rw [pow_succ,Nat.succ_mul]; exact product_bound ih hf

theorem factorial_cost (hp : 7 ≤ p) (j : ℕ) (hj : 3 ≤ j) :
    padicValNat p j.factorial ≤ j-3 := by
  have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (by omega : j≠0)
  have h' : 6*padicValNat p j.factorial ≤ (p-1)*padicValNat p j.factorial :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem exp_tail (hp : 7 ≤ p) {r : ℕ} (hr : 1≤r) (d : ℚ⟦X⟧)
    (h0 : d.constantCoeff=0) (hd : bounded p r d) :
    bounded p (3*r) (E d-(1+d+C (1/2 : ℚ)*d^2)) := by
  intro n
  let t (j : ℕ) := coeff n (d^j)/(j.factorial : ℚ)
  have hh : coeff n (E d) = ∑ j ∈ Finset.range (3+n), t j := by
    rw [E,coeff_subst' (HasSubst.of_constantCoeff_zero h0)]
    simp only [coeff_exp,smul_eq_mul,one_div]
    change (∑ᶠ (j : ℕ), (j.factorial : ℚ)⁻¹ * coeff n (d^j)) = _
    rw [finsum_eq_sum_of_support_subset _ (s:=Finset.range (3+n))]
    · apply Finset.sum_congr rfl; intro j _; dsimp [t]; ring
    · intro j hj
      by_contra h
      have hjn : n<j := by
        have h' : ¬j<3+n := fun he => h (Finset.mem_range.mpr he)
        omega
      have hz := (X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr h0) j)) n hjn
      exact hj (by dsimp only; rw [hz,mul_zero])
  rw [map_sub,hh,Finset.sum_range_add]
  have hinit : ∑ i ∈ Finset.range 3, t i = coeff n (1+d+C (1/2 : ℚ)*d^2) := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,t,pow_zero,pow_one,map_add,coeff_C_mul]
    norm_num [Nat.factorial]; ring
  rw [hinit,add_sub_cancel_left]
  apply pDvdRat_sum
  intro i _
  let j := 3+i
  have hcost := factorial_cost hp j (by dsimp [j]; omega)
  have hmul : i ≤ i*r := by simpa using Nat.mul_le_mul_left i hr
  have hE : i*r ≤ j*r := Nat.mul_le_mul_right _ (by dsimp [j]; omega)
  have hh' := pDvdRat_div_nat (Fact.out : p.Prime) (Nat.factorial_pos j)
    (show padicValNat p j.factorial ≤ i*r by rw [show i*r=i*r from rfl]; exact hcost.trans (by dsimp [j]; omega)) hE (pow_bound hd j n)
  simpa only [j,Nat.add_mul,Nat.add_sub_cancel_right,t] using hh'

#print axioms exp_tail
end AperyExpTransport
