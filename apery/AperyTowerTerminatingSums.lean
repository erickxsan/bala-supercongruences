import AperyTowerTerminating

namespace AperyTowerHarmonic
open Finset AperyLiftLocal AperyVariation AperyContiguous AperyEndpoint AperyLiftWeights
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

theorem scaled_argument_inverse (f : localRat p →+* R) (a j : ℕ) (lt : j<p^a) (v : R)
    (inv : (j+1:R)*v=1) : f (inclusiveArgument p a (j+1))=((p^a:ℕ):R)*v := by
  have h : ((j:localRat p)+1)*inclusiveArgument p a (j+1)=((p^a:ℕ):localRat p) := by
    apply Subtype.ext
    change ((j:ℚ)+1)*(inclusiveArgument p a (j+1):ℚ)=((p^a:ℕ):ℚ)
    rw [inclusive_value _ _ (Nat.succ_pos _) lt]
    push_cast
    field_simp
  have g := congrArg f h
  simp only [map_mul,map_add,map_one,map_natCast] at g
  linear_combination (norm := ring) v*g-f (inclusiveArgument p a (j+1))*inv

theorem scaleSum_inverse (f : localRat p →+* R) (a : ℕ) (ratio test : R → R)
    (r₀ : ratio 0=1) (t₀ : test 0=0) (J : ℕ→R) (inv : ∀ j : ℕ,(j+1:R)*J j=1) :
    scaleSum f a ratio test=∑ i ∈ range (p^a),
      (∏ j ∈ range i,ratio (((p^a:ℕ):R)*J j))*test (((p^a:ℕ):R)*J i) := by
  rw [scaleSum_eq _ _ _ _ r₀ t₀]
  apply sum_congr rfl
  intro i hi
  rw [scaled_argument_inverse f a i (mem_range.mp hi) _ (inv i)]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [scaled_argument_inverse f a j (lt_trans (mem_range.mp hj) (mem_range.mp hi)) _ (inv j)]

/-- Both raw hypergeometric sums at the two contiguous indices are the
actual triangular sums. The extra endpoint of the lower expression is zero. -/
theorem raw_scaleSum (f : localRat p →+* R) (a n : ℕ) (hn : n+1=p^a)
    (A B D E : R) (I J : ℕ → R) (inv : ∀ i : ℕ,(i+1:R)*J i=1)
    (reg : ∀ i, IsUnit (triangularDen D E (((p^a:ℕ):R)*J i)))
    (denInv : ∀ i≤n+1, den (((p^a:ℕ):R)*D) (((p^a:ℕ):R)*E) i*I i=1) :
    let m := ((p^a:ℕ):R)
    let u := triangularRatio A B D E
    rawSum (m*A) (m*B) I (n+1)=1+scaleSum f a u (triangularPlus A B D E) ∧
    rawSum (m*A) (m*B) I n=1+scaleSum f a u (triangularMinus A B D E) := by
  intro m u
  have hm : m=(n:R)+1 := by simp only [m,←hn,Nat.cast_succ]
  have I₀ : I 0=1 := by simpa [den,rising] using denInv 0 (Nat.zero_le _)
  have r₀ : u 0=1 := by simp [u,triangularRatio,triangularNum,triangularDen]
  have zeroPlus : triangularPlus A B D E 0=0 := by simp [triangularPlus]
  have zeroMinus : triangularMinus A B D E 0=0 := by simp [triangularMinus]
  have entry (k : ℕ) (hk : k<n+1) := factor_raw n k A B D E I J inv m hm reg (denInv (k+1) hk)
  have start (k : ℕ) : raw k (m*A) (m*B) I 0=1 := by simp [raw,bin,rising,I₀]
  constructor
  · rw [scaleSum_inverse _ _ _ _ r₀ zeroPlus J inv,←hn,rawSum,sum_range_succ',start,add_comm]
    congr 1
    exact sum_congr rfl fun i hi => by simpa only [u,Nat.cast_succ,←hm] using (entry i (mem_range.mp hi)).1
  · have tail : raw n (m*A) (m*B) I (n+1)=0 := by simp [raw,bin]
    have plus_one : rawSum (m*A) (m*B) I n=∑ k ∈ range ((n+1)+1),raw n (m*A) (m*B) I k := by
      rw [sum_range_succ,tail,add_zero]; rfl
    rw [scaleSum_inverse _ _ _ _ r₀ zeroMinus J inv,←hn,plus_one,sum_range_succ',start,add_comm]
    congr 1
    exact sum_congr rfl fun i hi => by simpa only [u,Nat.cast_succ,←hm] using (entry i (mem_range.mp hi)).2

#print axioms raw_scaleSum
end AperyTowerHarmonic

