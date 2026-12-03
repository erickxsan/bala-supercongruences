import AperyInteriorJet
import AperyJetExtraction
import AperyRightEdge
import AperyCartierDigit
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.ComputeDegree

namespace AperyInterior
open AperyVariation PowerSeries AperyContiguousCert
open scoped PowerSeries

variable {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] [CharP F p] in
theorem equations_regular (reg : RegularTo F p) (h₅ : (5:F) ≠ 0) (w : F) (hw : phi w=0) : jetEquations p w := by
  intro m hm n β v M L q
  let h := 5*n^5*(n+1)^6
  have hn : n ≠ 0 := by simpa only [n,Nat.cast_add,Nat.cast_one] using reg (m+1) (by omega) (by omega)
  have ht : n+1≠0 := by simpa only [n,Nat.cast_add,Nat.cast_one] using reg (m+1+1) (by omega) hm
  have hu : h≠0 := by dsimp [h]; exact mul_ne_zero (mul_ne_zero h₅ (pow_ne_zero _ hn)) (pow_ne_zero _ ht)
  refine ⟨q*j3 n w 0/h,q*k3 n w 0/h,?_⟩
  intro i hi
  exact extract (Y w (m+2)) (Y w (m+1)) (Y w m) ((n+1)^2) β (n^2) q h
    (q*j3 n w 0) (q*k3 n w 0) M L hu
    (scalar_jet_regular (π F) w hw fifth_zero m (fun _ pos le => reg _ pos (le.trans_lt hm)) h₅) i hi

theorem equations (hp : 7 ≤ p) (w : F) (hw : phi w=0) : jetEquations p w :=
  equations_regular (prime_regular (p:=p)) (prime_regular (p:=p) 5 (by decide) (by omega)) w hw

theorem fourth_exact [CharZero F] (w : F) (hw : phi w=0) (i : ℕ) :
    (i+2 : F)^2 * Z w (i+2) =
    middle F i * Z w (i+1) + (i+1 : F)^2 * Z w i -
    ((10-15*(w^2+w^3))*value F (i+2)/(i+2 : F)^2 +
    (10*(w^2+w^3)-10)*((i+1 : F)⁻¹^2+(i+2 : F)⁻¹^2)*value F (i+1) -
    5*value F i/(i+1 : F)^2) := by
  have reg : RegularTo F (i+3) := fun j pos _ => Nat.cast_ne_zero.mpr pos.ne'
  exact fourth_of_equations_regular reg w hw (equations_regular reg (by norm_num) w hw) i (by omega)

theorem fourth_recurrence (hp : 7 ≤ p) (w : F) (hw : phi w=0) : FourthRecurrence w p :=
  fourth_of_equations hp w hw (equations hp w hw)

theorem obstruction_zero (hp : 7 ≤ p) (s : Bool) : AperyReflection.obstruction p s = 0 := by
  let K := AlgebraicClosure (ZMod p)
  let P : Polynomial K := Polynomial.X^4+Polynomial.X^3+Polynomial.X^2+Polynomial.X+1
  have deg : P.degree=4 := by dsimp only [P]; compute_degree!
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_root P (by rw [deg]; decide)
  have root : phi w=0 := by simpa [Polynomial.IsRoot,P,phi] using hw
  exact AperyEndpoint.obstruction_of_fourth_recurrence hp w root (fourth_recurrence hp w root) s

theorem cartier_square_zero (hp : 7 ≤ p) (s : Bool) (i : ℕ) :
    coeff (p*i) (AperyCartierDigit.logDigit p s ^ 2) = 0 := by
  cases i with
  | zero => simp [AperyCartierDigit.logDigit,AperyCartierDigit.digit,coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply (R := ZMod p) (PowerSeries.mk _)]
  | succ i => rw [AperyCartierDigit.square_digit,obstruction_zero hp,neg_zero,zero_mul]

#print axioms cartier_square_zero
#print axioms fourth_exact
#print axioms fourth_recurrence
#print axioms obstruction_zero
end AperyInterior
