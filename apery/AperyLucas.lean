import AperyDiagonal
import Mathlib.Data.Nat.Choose.Lucas

namespace AperyLucas
variable {p : ℕ} [Fact p.Prime]

private abbrev C (p n k : ℕ) : ZMod p := n.choose k

private theorem chooseDigit (t a j b : ℕ) (hj : j < p) (hb : b < p) :
    C p (p*t+j) (p*a+b) = C p t a * C p j b := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := p*t+j) (k := p*a+b)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have e := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
  simpa [C, Nat.mul_add_div hp, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hb,
    Nat.div_eq_of_lt hj,Nat.div_eq_of_lt hb,mul_comm] using e

private theorem shiftDigit (t a j b : ℕ) (hj : j < p) (hb : b < p) :
    C p (p*(t+a)+(j+b)) (p*a+b) = C p (t+a) a * C p (j+b) b := by
  by_cases h : j+b < p
  · exact chooseDigit _ _ _ _ h hb
  · have h1 : j+b-p < b := by omega
    have h2 : j+b-p < p := by omega
    have eq1 : p*(t+a)+(j+b) = p*(t+a+1)+(j+b-p) := by
      rw [Nat.mul_succ]; omega
    have eq2 : j+b = p*1+(j+b-p) := by omega
    rw [eq1,chooseDigit _ _ _ _ h2 hb]
    have hzero : C p (j+b) b = 0 := by
      have hdig := chooseDigit 1 0 _ b h2 hb
      simp only [Nat.mul_zero, Nat.zero_add] at hdig
      rw [eq2, hdig]
      simp [C, Nat.choose_eq_zero_of_lt h1]
    simp [hzero, C, Nat.choose_eq_zero_of_lt h1]

def term (p x y z k : ℕ) : ZMod p := C p x k * C p y k * C p (z+k) k

def F (p x y z : ℕ) : ZMod p := ∑ k ∈ Finset.range (x+1), term p x y z k

omit [Fact p.Prime] in
private theorem pad (x y z N : ℕ) (h : x < N) :
    ∑ k ∈ Finset.range N, term p x y z k = F p x y z := by
  symm
  apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (show x+1 ≤ N by omega))
  · intro k hk
    have h' : x < k := by
      have := (Finset.mem_sdiff.mp hk).2; simp at this; omega
    simp [term,C,Nat.choose_eq_zero_of_lt h']
  · simp

theorem rectangles {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n p : ℕ) :
    ∑ k ∈ Finset.range (p*n), f k =
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range p, f (p*i+j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,Finset.sum_range_add,ih,Finset.sum_range_succ]

theorem lucas (u v w x y z : ℕ) (hx : x<p) (hy : y<p) (hz : z<p) :
    F p (p*u+x) (p*v+y) (p*w+z) = F p u v w * F p x y z := by
  rw [← pad _ _ _ (p*(u+1)) (by rw [Nat.mul_succ]; omega),rectangles]
  rw [F,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← pad _ _ _ p hx,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  simp only [term, show p*w+z+(p*i+j) = p*(w+i)+(z+j) by ring,
    chooseDigit _ _ _ _ hx hj',chooseDigit _ _ _ _ hy hj',shiftDigit _ _ _ _ hz hj']
  ring

omit [Fact p.Prime] in
private theorem inputF (s : Bool) (n : ℕ) (hn : 0 < n) :
    (AperyDiagonal.input s n : ZMod p) = F p n (n-1) (if s then n-1 else n) := by
  cases s <;> simp [AperyDiagonal.input,F,term,C,
    show ∀ j, n+j-1 = n-1+j by intro j; omega]

theorem input_lucas (s : Bool) (t j : ℕ) (hj : j < p) (h0 : 0 < j) :
    (AperyDiagonal.input s (p*t+j) : ZMod p) =
    F p t t t * (AperyDiagonal.input s j : ZMod p) := by
  rw [inputF _ _ (by omega),inputF _ _ h0,show p*t+j-1=p*t+(j-1) by omega]
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    apply lucas <;> omega

#print axioms lucas
#print axioms input_lucas
end AperyLucas

