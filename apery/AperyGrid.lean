import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace AperyGrid

variable {R : Type*} [CommRing R]

/-- Total-degree bound in terms of the two forward differences. -/
def Bound : ℕ → (ℕ → ℕ → R) → Prop
  | 0, f => (∀ x y, f (x+1) y = f x y) ∧ (∀ x y, f x (y+1) = f x y)
  | d+1, f => Bound d (fun x y => f (x+1) y - f x y) ∧
               Bound d (fun x y => f x (y+1) - f x y)

theorem constant (d : ℕ) (c : R) : Bound d (fun _ _ => c) := by
  induction d generalizing c with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | succ d ih => simpa [Bound] using And.intro (ih 0) (ih 0)

theorem add {d : ℕ} {f g : ℕ → ℕ → R} (hf : Bound d f) (hg : Bound d g) :
    Bound d (fun x y => f x y + g x y) := by
  induction d generalizing f g with
  | zero => exact ⟨fun x y => congrArg₂ (· + ·) (hf.1 x y) (hg.1 x y),
                    fun x y => congrArg₂ (· + ·) (hf.2 x y) (hg.2 x y)⟩
  | succ d ih =>
    constructor
    · convert ih hf.1 hg.1 using 3; ring
    · convert ih hf.2 hg.2 using 3; ring

theorem raise {d : ℕ} {f : ℕ → ℕ → R} (hf : Bound d f) : Bound (d+1) f := by
  induction d generalizing f with
  | zero =>
    constructor
    · simpa only [hf.1, sub_self] using (constant (R := R) 0 0)
    · simpa only [hf.2, sub_self] using (constant (R := R) 0 0)
  | succ d ih => exact ⟨ih hf.1, ih hf.2⟩

theorem shiftX {d : ℕ} {f : ℕ → ℕ → R} (hf : Bound d f) :
    Bound d (fun x y => f (x+1) y) := by
  induction d generalizing f with
  | zero => exact ⟨fun x y => hf.1 (x+1) y, fun x y => hf.2 (x+1) y⟩
  | succ d ih => exact ⟨ih hf.1, ih hf.2⟩

theorem swap {d : ℕ} {f : ℕ → ℕ → R} (hf : Bound d f) :
    Bound d (fun x y => f y x) := by
  induction d generalizing f with
  | zero => exact ⟨fun x y => hf.2 y x, fun x y => hf.1 y x⟩
  | succ d ih => exact ⟨ih hf.2, ih hf.1⟩

theorem mulX {d : ℕ} {f : ℕ → ℕ → R} (hf : Bound d f) :
    Bound (d+1) (fun x y => (x : R) * f x y) := by
  induction d generalizing f with
  | zero =>
    constructor
    · have h : (fun (x y : ℕ) => ((x+1 : ℕ) : R) * f (x+1) y - x * f x y) = f := by
        funext x y; rw [hf.1]; push_cast; ring
      rw [h]; exact hf
    · simpa only [hf.2, sub_self] using (constant (R := R) 0 0)
  | succ d ih =>
    constructor
    · have h := add (ih hf.1) (shiftX hf)
      convert h using 3; push_cast; ring
    · convert ih hf.2 using 3; ring

theorem mulY {d : ℕ} {f : ℕ → ℕ → R} (hf : Bound d f) :
    Bound (d+1) (fun x y => (y : R) * f x y) := swap (mulX (swap hf))

theorem monomial (i j : ℕ) (c : R) :
    Bound (i+j) (fun x y => (x : R)^i * (y : R)^j * c) := by
  induction i with
  | zero =>
    simp only [zero_add, pow_zero, one_mul]
    induction j with
    | zero => simpa using constant 0 c
    | succ j ih => convert mulY ih using 3; ring
  | succ i ih =>
    rw [Nat.succ_add]
    convert mulX ih using 3; ring

private theorem propagate {f : ℕ → ℕ → R} (origin : f 0 0 = 0) (hx : ∀ x y, f (x+1) y = f x y)
      (hy : ∀ x y, f x (y+1) = f x y) : ∀ x y, f x y = 0 := by
    intro x
    induction x with
    | zero =>
      intro y
      induction y with
      | zero => exact origin
      | succ y ih => exact (hy 0 y).trans ih
    | succ x ih => exact fun y => (hx x y).trans (ih y)
/-- Newton interpolation using a simplex of samples, even in small characteristic. -/
theorem simplex {d : ℕ} {f : ℕ → ℕ → R} (hf : Bound d f)
    (samples : ∀ x y, x+y ≤ d → f x y = 0) : ∀ x y, f x y = 0 := by
  induction d generalizing f with
  | zero => exact propagate (samples 0 0 (by omega)) hf.1 hf.2
  | succ d ih =>
    apply propagate (samples 0 0 (by omega))
    · have h := ih hf.1 (by
        intro x y hxy
        simp only [samples (x+1) y (by omega), samples x y (by omega), sub_self])
      exact fun x y => sub_eq_zero.mp (h x y)
    · have h := ih hf.2 (by
        intro x y hxy
        simp only [samples x (y+1) (by omega), samples x y (by omega), sub_self])
      exact fun x y => sub_eq_zero.mp (h x y)

#print axioms monomial
#print axioms simplex
end AperyGrid

