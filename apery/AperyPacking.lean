import AperyTables
import Mathlib.Data.Nat.ModEq

namespace AperyPacking
open AperyTables

def pack (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => f 0 + b*pack b (fun i => f (i+1)) k

def conv (f g : ℕ → ℕ) (k : ℕ) := ∑ i ∈ Finset.range (k+1), f i * g (k-i)

private theorem conv_succ (f g : ℕ → ℕ) (k : ℕ) :
    conv f g (k+1) = f 0*g (k+1)+conv (fun i => f (i+1)) g k := by
  rw [conv,Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.add_sub_add_right,conv, Nat.add_comm (f 0 * _)]

private theorem linear (b h : ℕ) (f g : ℕ → ℕ) (k : ℕ) :
    pack b (fun i => h*f i+g i) k = h*pack b f k+pack b g k := by
  induction k generalizing f g with
  | zero => simp [pack]
  | succ k ih =>
    simp only [pack]
    rw [ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

private theorem dropLast (b : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pack b f (n+1) = pack b f n + b^n*f n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    change f 0+b*pack b (fun i => f (i+1)) (n+1) = _
    rw [ih]
    simp only [pack,pow_succ]
    ring

theorem product (b n : ℕ) (f g : ℕ → ℕ) :
    pack b f n * pack b g n ≡ pack b (conv f g) n [MOD b^n] := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have ht : pack b g (n+1) ≡ pack b g n [MOD b^n] := by
      rw [dropLast, Nat.ModEq, Nat.add_mul_mod_self_left]
    have tr := ((ht.mul_left (pack b (fun i => f (i+1)) n)).trans
                     (ih (fun i => f (i+1)) g)).mul_left' b
    rw [pow_succ'] 
    calc
      _ = f 0*pack b g (n+1) + b*(pack b (fun i => f (i+1)) n *pack b g (n+1)) := by
        change (f 0 + b * pack b (fun i => f (i+1)) n) * _ = _; ring
      _ ≡ _ [MOD b*b^n] := tr.add_left _
      _ = pack b (conv f g) (n+1) := by
        change f 0*(g 0+b*pack b (fun i => g (i+1)) n)+_ = conv f g 0+b*pack b (fun i => conv f g (i+1)) n
        simp_rw [conv_succ]
        rw [linear]
        simp [conv]
        ring

private theorem uniqueDigits (b n : ℕ) (hb : 0 < b) (f g : ℕ → ℕ)
    (hf : ∀ i < n, f i < b) (hg : ∀ i < n, g i < b)
    (h : pack b f n ≡ pack b g n [MOD b^n]) : ∀ i < n, f i = g i := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    rw [pack,pack,pow_succ'] at h
    have hlow : f 0 = g 0 := by
      have t := Nat.ModEq.of_dvd (dvd_mul_right b (b^n)) h
      simpa [Nat.ModEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0 (by omega)),
        Nat.mod_eq_of_lt (hg 0 (by omega))] using t
    rw [hlow] at h
    have tail := Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt hb) (h.add_left_cancel' _)
    intro i hi
    cases i with
    | zero => exact hlow
    | succ i => exact ih (fun k => f (k+1)) (fun k => g (k+1))
                 (fun k hk => hf _ (by omega)) (fun k hk => hg _ (by omega)) tail i (by omega)

/-- A single product of packed nonnegative integers checks a whole triangular
    convolution. Bounds on each input guarantee that every digit is carry-free. -/
theorem checked_product (b n U V : ℕ) (f g h : ℕ → ℕ)
    (hf : ∀ i : Fin n, f i.val ≤ U) (hg : ∀ i : Fin n, g i.val ≤ V)
    (hh : ∀ i : Fin n, h i.val < b) (bound : n*(U*V)<b)
    (packed : pack b f n * pack b g n ≡ pack b h n [MOD b^n]) :
    ∀ i : Fin n, conv f g i.val = h i.val := by
  have hc (k : ℕ) (hk : k<n) : conv f g k < b := by
    unfold conv
    calc
      _ ≤ ∑ _ ∈ Finset.range (k+1), U*V := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        exact Nat.mul_le_mul (hf ⟨i,by omega⟩) (hg ⟨k-i,by omega⟩)
      _ ≤ n*(U*V) := by simp; gcongr; omega
      _ < b := bound
  exact fun i => uniqueDigits b n (by omega) (conv f g) h hc
    (fun k hk => hh ⟨k,hk⟩) ((product b n f g).symm.trans packed) i.val i.isLt

theorem diagonal (p : Bool) (n b U V : ℕ) (a c : ℕ → ℕ)
    (h0 : a 0 = 1) (hc : ∀ i : Fin n, AperyDiagonal.input p (i.val+1) = c i.val)
    (bounds : ∀ i : Fin n, n*c i.val ≤ U ∧ a i.val ≤ V ∧ a (i.val+1)*(i.val+1)<b)
    (safe : n*(U*V)<b)
    (packed : pack b (fun i => n*c i) n * pack b a n ≡
      pack b (fun k => a (k+1)*(k+1)) n [MOD b^n]) :
    AperyDiagonal.u p n = (a n : ℚ) := by
  apply AperyDiagonal.table _ _ _ h0
  intro k
  have h := checked_product b n U V (fun i => n*c i) a (fun i => a (i+1)*(i+1))
    (fun i => (bounds i).1) (fun i => (bounds i).2.1) (fun i => (bounds i).2.2) safe packed k
  rw [← h]
  unfold conv
  apply Finset.sum_congr rfl
  intro i hi
  have := hc ⟨i, by have := Finset.mem_range.mp hi; omega⟩
  rw [this]

#print axioms checked_product
end AperyPacking

