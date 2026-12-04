import AperyTowerMatrix
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic

namespace AperyTowerMatrix
open Matrix AperyScaleSeven

/-- At each finite precision the entire interior denominator is a unit
as a polynomial, before evaluating the parameter. -/
theorem interior_unit (p N : ℕ) [Fact p.Prime] (t : Polynomial (ZMod (p^N))) :
    IsUnit (factors ((p:Polynomial (ZMod (p^N)))*t) (p-1)) := by
  let R := Polynomial (ZMod (p^N))
  have nil : IsNilpotent ((p:R)*t) := by
    refine ⟨N,?_⟩
    have z : (p:ZMod (p^N))^N=0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
    have z' := congrArg (Polynomial.C : ZMod (p^N) →+* R) z
    simpa [mul_pow] using congrArg (fun x : R => x*t^N) z'
  have loop (k : ℕ) (hk : k<p) : IsUnit (factors ((p:R)*t) k) := by
    induction k with
    | zero => simp [factors]
    | succ k ih =>
      have hc : Nat.Coprime (k+1) p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) hk)).symm
      have hu := (ZMod.isUnit_iff_coprime (k+1) (p^N)).mpr (hc.pow_right N)
      have h : IsUnit (↑(k+1):R) := by
        simpa only [map_natCast] using hu.map (Polynomial.C : ZMod (p^N) →+* R)
      rw [factors,add_assoc,← Nat.cast_succ]
      exact (nil.isUnit_add_right_of_commute h (Commute.all ..)).mul (ih (by omega))
  exact loop _ (Nat.sub_lt (Fact.out : p.Prime).pos (by decide))

private theorem cleared_seven {R : Type*} [CommRing R] (t : R) :
    block (7*t) 7 = (49*(factors (7*t) 6)^2) • step t+(7:R)^5 • quotient t := by
  have h := initial t
  simp only [block, mul_one, add_zero, Nat.cast_ofNat, Nat.cast_zero, Matrix.mul_assoc] at *
  simp only [factors, Nat.cast_ofNat, Nat.cast_zero, add_zero, mul_one]
  convert h using 3 <;> ring

/-- The exceptional base of the descent after clearing the nonunit factor
49. The correction matrix exists at every polynomial precision. -/
theorem seven_first_descent (N : ℕ) (t : Polynomial (ZMod (7^N))) :
    ∃ D : Matrix (Fin 2) (Fin 2) (Polynomial (ZMod (7^N))),
      block (7*t) 7 = (49*(factors (7*t) 6)^2) • (step t+(7:Polynomial (ZMod (7^N)))^3 • D) := by
  let R := Polynomial (ZMod (7^N))
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hu : IsUnit ((factors (7*t) 6)^2) := (interior_unit 7 N t).pow 2
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp hu
  refine ⟨d • quotient t,?_⟩
  rw [cleared_seven,smul_add]
  rw [add_right_inj]
  simp only [smul_smul]
  have scalar {S : Type} [CommRing S] (x y : S) (h : x*y=1) :
      (7:S)^5 = 49*x*(7^3*y) := by linear_combination (norm := ring) -(7:S)^5*h
  simpa only [mul_assoc] using congrArg (fun c:R => c • quotient t) (scalar _ _ hd)

#print axioms interior_unit
#print axioms seven_first_descent
end AperyTowerMatrix
