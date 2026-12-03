import AperySecondScalar

namespace AperySecondScalar
open AperyReflection AperyLucas
variable {p : ℕ} [Fact p.Prime]

def convolution (p : ℕ) (m : ℕ) : ZMod p :=
  ∑ k ∈ Finset.range m, b p k*b p (m-1-k)

theorem b_lucas (t j : ℕ) (hj : j < p) : b p (p*t+j)=b p t*b p j := by
  have he (m : ℕ) : F p m m m=b p m := by
    simp [F,term,b,BN,pow_two]
  simpa only [he] using lucas (p:=p) t t t j j j hj hj hj

theorem convolution_lucas (hp : 7 ≤ p) (h : ℕ) :
    convolution p (p*h) = D p * convolution p h := by
  simp only [convolution]
  rw [rectangles,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hle : t+1≤h := Finset.mem_range.mp ht
  rw [D,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hidx : p*h-1-(p*t+j)=p*(h-1-t)+(p-1-j) := by
    have e1 : h=(t+1)+(h-1-t) := by omega
    have e2 : p*h=p*t+p+p*(h-1-t) := by conv => lhs; rw [e1,Nat.mul_add,Nat.mul_succ]
    omega
  rw [hidx,b_lucas t j hj',b_lucas (h-1-t) (p-1-j) (by omega),reflection (by omega) j hj']
  ring

#print axioms convolution_lucas
end AperySecondScalar
