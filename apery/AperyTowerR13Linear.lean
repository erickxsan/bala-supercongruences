import AperyTowerR13Arguments

namespace AperyTowerHarmonic
open Finset AperyLiftLocal
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

/-- Removing a multiple of ratio-1 changes every terminating triangular
sum by the same constant, including the height-zero sum. -/
theorem scaleSum_linear (f : localRat p →+* R) (a : ℕ) (ratio test : R → R)
    (last : ratio 1=0) (c : R) :
    scaleSum f a ratio (fun x => test x+c*(ratio x-1))=scaleSum f a ratio test-c := by
  let u := fun i => ratio (f (scaleArgument p a i))
  let P := fun n => ∏ k ∈ range n,u k
  have delta (i : ℕ) : P i*(u i-1)=P (i+1)-P i := by
    change _ = (∏ k ∈ range (i+1),u k)-_
    rw [prod_range_succ]; ring
  have telescope (n : ℕ) : (∑ i ∈ range n,P i*(u i-1))=P n-1 := by
    induction n with
    | zero => simp [P]
    | succ n ih => rw [sum_range_succ,ih,delta]; ring
  have stop : P (p^a+1)=0 := by simp [P,u,prod_range_succ,scaleArgument_last,last]
  unfold scaleSum
  simp only [mul_add,sum_add_distrib]
  have sep : (∑ i ∈ range (p^a+1),P i*(c*(u i-1)))=c*(∑ i ∈ range (p^a+1),P i*(u i-1)) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [sep,telescope,stop]
  ring

#print axioms scaleSum_linear
end AperyTowerHarmonic

