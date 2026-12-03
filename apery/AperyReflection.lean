import AperyRecurrence
import AperyLucas
import AperyWronskian
import Mathlib.Algebra.Field.ZMod

namespace AperyReflection
open AperyInputs AperyDiagonal

def BN (n : ℕ) := ∑ j ∈ Finset.range (n+1), n.choose j ^ 2 * (n+j).choose j

private theorem rational_B (n : ℕ) : (BN n : ℚ) = B n := by simp [BN,B]

theorem bn_rec (n : ℕ) :
    (n+2)^2*BN (n+2) = (11*(n+1)*(n+2)+3)*BN (n+1)+(n+1)^2*BN n := by
  have h := AperyRecurrence.recurrence n
  simp only [← rational_B] at h
  exact_mod_cast h

variable {p : ℕ} [Fact p.Prime]

abbrev b (p n : ℕ) : ZMod p := BN n

theorem rec (n : ℕ) : (n+2 : ZMod p)^2*b p (n+2) =
    (11*(n+1 : ZMod p)*(n+2)+3)*b p (n+1)+(n+1 : ZMod p)^2*b p n := by
  have h := congrArg (Nat.cast : ℕ → ZMod p) (bn_rec n)
  push_cast at h
  exact h

theorem last : b p (p-1) = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  simp only [b, BN, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j hj h0
    have hlt : j < p := by have := Finset.mem_range.mp hj; omega
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=p-1+j) (k:=j)
    have hh := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    rw [show p-1+j=p+(j-1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (show j-1<p by omega),
      Nat.mod_eq_of_lt hlt,Nat.choose_eq_zero_of_lt (show j-1<j by omega),Nat.zero_mul,
      Nat.cast_zero] at hh
    rw [show p-1+j=p+(j-1) by omega,hh,mul_zero]
  · simp

private theorem negindex (k : ℕ) (hk : k ≤ p) :
    ((p-k : ℕ) : ZMod p) = -(k : ZMod p) := by simp [Nat.cast_sub hk]

theorem reflection (hp : 5 ≤ p) (j : ℕ) (hj : j < p) :
    b p (p-1-j) = (-1 : ZMod p)^j * b p j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simpa [b, BN] using (last (p:=p))
    | 1 =>
      have hr := rec (p:=p) (p-2)
      rw [show p-2+2=p by omega,show p-2+1=p-1 by omega,last,
        negindex 2 (by omega)] at hr
      push_cast at hr
      have bo : b p 1 = 3 := by norm_num [b,BN,Finset.sum_range_succ,Nat.choose]
      rw [bo,show p-1-1=p-2 by omega]
      linear_combination -hr
    | j+2 =>
      have h1 := ih j (by omega) (by omega)
      have h2 := ih (j+1) (by omega) (by omega)
      have hR := rec (p:=p) (p-(j+3))
      have hz := negindex (p:=p) (j+3) (by omega)
      rw [show p-(j+3)+2=p-1-j by omega,show p-(j+3)+1=p-1-(j+1) by omega,
        h1,h2,hz,show p-(j+3)=p-1-(j+2) by omega] at hR
      have hi : (j+2 : ZMod p) ≠ 0 := by
        have ht : ((j+2 : ℕ) : ZMod p) ≠ 0 := fun e =>
          (Nat.not_dvd_of_pos_of_lt (by omega) hj) ((ZMod.natCast_eq_zero_iff _ _).1 e)
        simpa using ht
      apply mul_left_cancel₀ (pow_ne_zero 2 hi)
      push_cast at hR
      rw [pow_succ (-1 : ZMod p) j] at hR
      rw [show (-1 : ZMod p)^(j+2) = (-1)^j by rw [pow_add]; norm_num]
      linear_combination -hR - (-1 : ZMod p)^j * rec (p:=p) j

theorem plus (i : ℕ) : 5 * (input true (i+1) : ZMod p) = b p (i+1)+2*b p i := by
  have h := linear_input i true
  simp only [↓reduceIte, one_mul, ← rational_B] at h
  have hh : 5*input true (i+1) = BN (i+1)+2*BN i := by exact_mod_cast h
  exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) hh

theorem minus (i : ℕ) : 5 * (input false (i+1) : ZMod p) = 2*b p (i+1)-b p i := by
  have h := linear_input i false
  simp only [Bool.false_eq_true, ↓reduceIte, ← rational_B] at h
  have h' : (5 : ℚ)*input false (i+1) + BN i = 2*BN (i+1) := by linarith
  have hh : 5*input false (i+1)+BN i = 2*BN (i+1) := by exact_mod_cast h'
  apply eq_sub_of_add_eq
  exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) hh

def obstruction (p : ℕ) [Fact p.Prime] (s : Bool) : ZMod p :=
  ∑ i ∈ Finset.range (p-1), (input s (i+1) : ZMod p) * input s (p-1-i) / (i+1 : ZMod p)^2

theorem obstruction_formula (hp : 5 ≤ p) (s : Bool) :
    (if s then (25 : ZMod p) else -25) * obstruction p s =
      ∑ i ∈ Finset.range (p-1), AperyWronskian.fullTerm (b p) i := by
  rw [obstruction,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have a := reflection hp i (by omega)
  have b' := reflection hp (i+1) (by omega)
  have ij : p-1-(i+1)+1 = p-1-i := by omega
  have hplus := plus (p:=p) (p-1-(i+1))
  have hminus := minus (p:=p) (p-1-(i+1))
  rw [ij,a,b'] at hplus hminus
  cases s
  · change (-25 : ZMod p) * (_ * _ / _) = _
    rw [show ∀ a b c : ZMod p, -25*(a*b/c) = -(5*a)*(5*b)/c by intros; ring]
    rw [minus,hminus]
    simp only [AperyWronskian.fullTerm,pow_succ (-1 : ZMod p)]
    ring
  · change (25 : ZMod p) * (_ * _ / _) = _
    rw [show ∀ a b c : ZMod p, 25*(a*b/c) = (5*a)*(5*b)/c by intros; ring]
    rw [plus,hplus]
    simp only [AperyWronskian.fullTerm,pow_succ (-1 : ZMod p)]
    ring

#print axioms reflection
#print axioms obstruction_formula
end AperyReflection

