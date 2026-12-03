import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

namespace AperyResidues
open Polynomial
variable {p : ℕ} [Fact p.Prime]

private theorem digit (i : Fin p) : ZMod.finEquiv p i = (i.val : ZMod p) := by
  cases p with
  | zero => exact Fin.elim0 i
  | succ n => exact (Fin.natCast_eq_mk i.isLt).symm

theorem prod_range_field {A : Type*} [CommMonoid A] (f : ZMod p → A) :
    ∏ j ∈ Finset.range p, f j = ∏ j : ZMod p, f j := by
  rw [← Fin.prod_univ_eq_prod_range]
  simp_rw [← digit]
  exact Equiv.prod_comp (ZMod.finEquiv p).toEquiv f

theorem sum_range_field {A : Type*} [AddCommMonoid A] (f : ZMod p → A) :
    ∑ j ∈ Finset.range p, f j = ∑ j : ZMod p, f j := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [← digit]
  exact Equiv.sum_comp (ZMod.finEquiv p).toEquiv f

theorem wilson_polynomial :
    ∏ j ∈ Finset.range (p-1), (X+C ((j+1 : ℕ) : ZMod p)) = X^(p-1)-1 := by
  have hp := (Fact.out : p.Prime).one_lt
  have hm : (X^p-X : (ZMod p)[X]).Monic := monic_X_pow_sub (by simpa using hp)
  have hroots : (X^p-X : (ZMod p)[X]).roots = Finset.univ.val := by
    simpa using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have hd := FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp
  have h := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by rw [hroots,hd]; simp)
  rw [hroots] at h
  have he : ∏ j : ZMod p, (X+C j) = X^p-X := by
    calc
      _ = ∏ j : ZMod p, (X-C ((Equiv.neg (ZMod p)) j)) := by
        apply Finset.prod_congr rfl
        intro j _
        change X + C j = X - C (-j)
        rw [map_neg,sub_neg_eq_add]
      _ = ∏ j : ZMod p, (X-C j) := Equiv.prod_comp (Equiv.neg (ZMod p))
        (fun j : ZMod p => (X-C j : (ZMod p)[X]))
      _ = _ := h
  have full := (prod_range_field (fun i : ZMod p => X+C i)).trans he
  conv at full => lhs; arg 1; rw [← Nat.sub_add_cancel (show 1 ≤ p by omega)]
  rw [Finset.prod_range_succ'] at full
  simp only [Nat.cast_zero,map_zero,add_zero] at full
  apply mul_right_cancel₀ (X_ne_zero (R:=ZMod p))
  rw [full, sub_mul, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ p by omega), one_mul]

theorem unit_product {A : Type*} [CommRing A] [CharP A p] (x : A) :
    ∏ j ∈ Finset.range (p-1), (x+(j+1 : A)) = x^(p-1)-1 := by
  let f := ZMod.castHom (dvd_refl p) A
  have h := congrArg (Polynomial.eval₂RingHom f x) (wilson_polynomial (p:=p))
  simpa [f,Polynomial.eval₂_at_apply] using h

theorem inv_power_sum (d : ℕ) (hd : 0 < d) (h : d < p-1) :
    ∑ j ∈ Finset.range (p-1), ((j+1 : ZMod p)⁻¹)^d = 0 := by
  have eqn := Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x : ZMod p => x^d)
  have ht := (sum_range_field (fun x : ZMod p => x⁻¹^d)).trans
    (eqn.trans (FiniteField.sum_pow_lt_card_sub_one _ d (by simpa using h)))
  have pos := (Fact.out : p.Prime).pos
  conv at ht => lhs; arg 1; rw [← Nat.sub_add_cancel (show 1 ≤ p by omega)]
  rw [Finset.sum_range_succ'] at ht
  simpa [zero_pow hd.ne'] using ht

#print axioms unit_product
#print axioms inv_power_sum
end AperyResidues

