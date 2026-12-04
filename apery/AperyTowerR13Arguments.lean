import AperyTowerR13Boundary

namespace AperyTowerHarmonic
open Finset AperyLiftLocal AperyTowerTriangular OeisA363986Part23

variable {p : ℕ} [Fact p.Prime]

/-- Recursively extend the pure-power arguments outside their summation range.
Inside the range the argument at i>0 is p^a/i, including the endpoint. -/
def scaleArgument (p : ℕ) [Fact p.Prime] : ℕ → ℕ → localRat p
  | 0, i => if i=1 then 1 else 0
  | a+1, i => if p∣i then scaleArgument p a (i/p)
      else (p:localRat p)^(a+1)*unitInverse p i

@[simp] theorem scaleArgument_zero (a : ℕ) : scaleArgument p a 0=0 := by
  induction a with
  | zero => simp [scaleArgument]
  | succ a ih => simp [scaleArgument,ih]

theorem scaleArgument_value (a i : ℕ) (hi : 0 < i) (le : i≤p^a) :
    (scaleArgument p a i:ℚ)=(p:ℚ)^a/i := by
  induction a generalizing i with
  | zero =>
    simp only [pow_zero] at le
    obtain rfl : i=1 := by omega
    simp [scaleArgument]
  | succ a ih =>
    by_cases d : p∣i
    · obtain ⟨j,rfl⟩ := d
      have jpos : 0 < j := Nat.pos_of_mul_pos_left hi
      rw [pow_succ'] at le
      have jle := Nat.le_of_mul_le_mul_left le (Fact.out : p.Prime).pos
      simp only [scaleArgument,dvd_mul_right,if_true,Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
      rw [ih _ jpos jle,Nat.cast_mul,pow_succ']
      field_simp [show (p:ℚ)≠0 by exact_mod_cast (Fact.out : p.Prime).ne_zero]
    · simp [scaleArgument,unitInverse,d,div_eq_mul_inv]

theorem scaleArgument_eq (a i : ℕ) (hi : 0 < i) (le : i≤p^a) :
    scaleArgument p a i=inclusiveArgument p a i := by
  apply Subtype.ext
  exact (scaleArgument_value a i hi le).trans (inclusive_value a i hi le).symm

theorem scaleArgument_last (a : ℕ) : scaleArgument p a (p^a)=1 := by
  rw [scaleArgument_eq a _ (pow_pos (Fact.out : p.Prime).pos _) le_rfl]
  simp [inclusiveArgument]

theorem scaleArgument_dvd {a i : ℕ} (lt : i < p^a) :
    (p:localRat p) ∣ scaleArgument p a i := by
  by_cases z : i=0
  · simp [z]
  · have pos := Nat.pos_of_ne_zero z
    simpa only [pow_one] using local_dvd (scaleArgument p a i) 1 (by
      rw [scaleArgument_value a i pos lt.le]; exact proper_argument pos lt)

theorem scaleArgument_multiple (a b : ℕ) :
    scaleArgument p (a+1) (p*b)=scaleArgument p a b := by
  simp [scaleArgument,Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]

theorem scaleArgument_unit (a b j : ℕ) (pos : 0 < j) (lt : j < p) :
    scaleArgument p (a+1) (p*b+j)=(p:localRat p)^(a+1)*unitInverse p (p*b+j) := by
  have h : ¬p∣p*b+j := fun d => Nat.not_dvd_of_pos_of_lt pos lt
    ((Nat.dvd_add_iff_right (dvd_mul_right p b)).mpr d)
  simp [scaleArgument,h]

variable {R : Type*} [CommRing R]

def scaleSum (f : localRat p →+* R) (a : ℕ) (ratio test : R → R) :=
  ∑ i ∈ range (p^a+1),
    (∏ k ∈ range i,ratio (f (scaleArgument p a k)))*test (f (scaleArgument p a i))

theorem scaleSum_eq (f : localRat p →+* R) (a : ℕ) (ratio test : R → R)
    (h₀ : ratio 0=1) (t₀ : test 0=0) :
    scaleSum f a ratio test=∑ b ∈ range (p^a),
      (∏ i ∈ range b,ratio (f (inclusiveArgument p a (i+1))))*
        test (f (inclusiveArgument p a (b+1))) := by
  rw [scaleSum,sum_range_succ']
  simp only [scaleArgument_zero,map_zero,t₀,mul_zero,add_zero]
  apply sum_congr rfl
  intro b hb
  rw [prod_range_succ',scaleArgument_zero,map_zero,h₀,mul_one,
    scaleArgument_eq _ _ (Nat.succ_pos _) (mem_range.mp hb)]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [scaleArgument_eq _ _ (Nat.succ_pos _) (by have := mem_range.mp hi; have := mem_range.mp hb; omega)]

#print axioms scaleSum_eq
end AperyTowerHarmonic

