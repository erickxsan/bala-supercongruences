import AperyTowerEndpoint

namespace AperyTowerTriangular

open Finset OeisA363986Part23
variable {A B : Type*} [CommRing A] [CommRing B]

/-- The argument of each proper term of a pure-power triangular sum lies in pℤ_(p). -/
theorem proper_argument {p : ℕ} [Fact p.Prime] {s i : ℕ} (hi : 0 < i) (hlt : i < p ^ s) :
    pDvdRat p 1 ((p:ℚ)^s/i) := by
  have hv : padicValNat p i < s := by
    by_contra! h
    exact (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hi ((padicValNat_dvd_iff_le hi.ne').mpr h))
  have h := pDvdRat_div_nat (Fact.out : p.Prime) hi (le_refl (padicValNat p i))
    hv.le (AperyBernoulli.prime_power (p:=p) s)
  exact pDvdRat_mono (by omega) h

/-- Zero-based arguments: index k represents n/(k+1). -/
def prefixProduct (R : A → A) (x : ℕ → A) (k : ℕ) := ∏ j ∈ range k, R (x j)
def triangular (R F : A → A) (x : ℕ → A) (n : ℕ) :=
  ∑ k ∈ range n, prefixProduct R x k * F (x k)

theorem difference_sum (R : A → A) (x : ℕ → A) (n : ℕ) :
    triangular R (fun y => R y-1) x n = prefixProduct R x n-1 := by
  induction n with
  | zero => simp [triangular,prefixProduct]
  | succ n ih =>
    unfold triangular at ih ⊢
    rw [sum_range_succ,ih]
    simp only [prefixProduct,prod_range_succ]
    ring

/-- Removing the linear term shifts both scales by the same constant,
including the scale n=1. -/
theorem remove_linear (R F : A → A) (x : ℕ → A) (n : ℕ) (c : A)
    (hx : R (x n)=0) :
    triangular R (fun y => F y-c*(R y-1)) x (n+1) = triangular R F x (n+1)+c := by
  have z := difference_sum R x (n+1)
  rw [show prefixProduct R x (n+1)=0 by simp [prefixProduct,prod_range_succ,hx]] at z
  unfold triangular at z ⊢
  simp_rw [show ∀ k, prefixProduct R x k * (F (x k)-c*(R (x k)-1)) =
      prefixProduct R x k*F (x k)-prefixProduct R x k*(c*(R (x k)-1)) from fun k => mul_sub ..]
  rw [sum_sub_distrib]
  rw [show (∑ k ∈ range (n+1), prefixProduct R x k * (c*(R (x k)-1))) =
    c * ∑ k ∈ range (n+1), prefixProduct R x k*(R (x k)-1) by
      rw [mul_sum]; apply sum_congr rfl; intros; ring, z]
  ring

/-- R13 at residue precision. F takes values in the integral coefficient
ring even at the last argument x n=1, as required by the audit. -/
theorem endpoint_residue (f : A →+* B) (R F : A → A) (x : ℕ → A) (n : ℕ)
    (hx : x n=1) (hR : ∀ i<n, f (R (x i))=1) (hF : ∀ i<n, f (F (x i))=0) :
    f (triangular R F x (n+1)) = f (F 1) := by
  rw [triangular,sum_range_succ,map_add,map_sum]
  have z : (∑ i ∈ range n, f (prefixProduct R x i * F (x i))) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [map_mul,hF i (mem_range.mp hi),mul_zero]
  rw [z,zero_add,map_mul,hx,prefixProduct,map_prod]
  simp [prod_eq_one (fun i hi => hR i (mem_range.mp hi))]

/-- The denominators at the exceptional endpoint are units over the
integral coefficient ring before reduction modulo p. -/
theorem endpoint_denominator (d e : A) (hd : d^5=0) (he : e^5=0) :
    IsUnit ((1+d)*(1+e)) := by
  have unit (a : A) (ha : a^5=0) : IsUnit (1+a) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨1-a+a^2-a^3+a^4,?_⟩
    linear_combination ha
  exact (unit d hd).mul (unit e he)

#print axioms proper_argument
#print axioms remove_linear
#print axioms endpoint_residue
#print axioms endpoint_denominator
end AperyTowerTriangular
