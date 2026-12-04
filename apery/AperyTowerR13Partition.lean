import AperyTowerR13Boundary

namespace AperyTowerTriangular
open Finset

variable {R : Type*} [CommRing R]

def before (L : ℕ → R) (n : ℕ) := ∏ i ∈ range n,L i

/-- A triangular sum whose term is indexed by its actual positive denominator.
Index zero is included as a harmless zero summand in the application. -/
def inclusiveSum (L F : ℕ → R) (n : ℕ) := ∑ i ∈ range (n+1),before L i*F i

private theorem product_rect (A : ℕ → R) (t p : ℕ) :
    before A (p*t)=∏ b ∈ range t, before (fun j => A (p*b+j)) p := by
  induction t with
  | zero => simp [before]
  | succ t ih =>
    change (∏ j ∈ range (p*(t+1)),A j)=_
    rw [Nat.mul_succ,prod_range_add,prod_range_succ]
    exact congrArg (fun q => q*_) ih

/-- At multiples the low prefix stops immediately before the lower
index. At a proper offset it includes the value at that lower index. -/
theorem split_prefix {p : ℕ} (pos : 0 < p) (H L U : ℕ → R)
    (mult : ∀ b, H (p*b)=L b) (neutral : ∀ b,U (p*b)=1)
    (unit : ∀ b j, 0 < j → j < p → H (p*b+j)=U (p*b+j)) (b : ℕ) :
    before H (p*b)=before L b*before U (p*b) ∧ ∀ j, 0 < j → j < p →
      before H (p*b+j)=before L (b+1)*before U (p*b+j) := by
  have remainder (b t : ℕ) (posT : 0 < t) (le : t≤p) :
      before (fun j => H (p*b+j)) t=L b*before (fun j => U (p*b+j)) t := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero posT.ne'
    simp only [before,prod_range_succ',Nat.add_zero,mult,neutral,mul_one]
    rw [mul_comm (L b)]
    congr 1
    exact prod_congr rfl (fun i hi => unit b _ (Nat.succ_pos _) (by have := mem_range.mp hi; omega))
  have mid : before H (p*b)=before L b*before U (p*b) := by
    rw [product_rect,product_rect U]
    simp_rw [remainder _ p pos le_rfl]
    rw [prod_mul_distrib]
    rfl
  refine ⟨mid,?_⟩
  intro j posj lt
  have tail (A : ℕ → R) : before A (p*b+j)=before A (p*b)*before (fun i => A (p*b+i)) j :=
    prod_range_add ..
  rw [tail H,tail U,mid,remainder _ _ posj lt.le,show before L (b+1)=before L b*L b from prod_range_succ ..]
  ring

theorem partition_difference {p : ℕ} (pos : 0 < p) (H L U F G V : ℕ → R) (t : ℕ)
    (mult : ∀ b, H (p*b)=L b) (neutral : ∀ b,U (p*b)=1)
    (unit : ∀ b j, 0 < j → j < p → H (p*b+j)=U (p*b+j))
    (multF : ∀ b,F (p*b)=G b) (unit0 : ∀ b,V (p*b)=0)
    (unitF : ∀ b j, 0 < j → j < p → F (p*b+j)=V (p*b+j)) :
    inclusiveSum H F (p*t)-inclusiveSum L G t =
      (∑ b ∈ range t,before L (b+1)*G (b+1)*(before U (p*(b+1))-1))+
      ∑ b ∈ range t, before L (b+1)*∑ j ∈ range p,before U (p*b+j)*V (p*b+j) := by
  have extendSum (A Z : ℕ → R) (n k : ℕ) : inclusiveSum A Z (n+k)=
      inclusiveSum A Z n+∑ j ∈ range k,before A (n+(j+1))*Z (n+(j+1)) := by
    rw [inclusiveSum,inclusiveSum,show n+k+1=(n+1)+k from by omega,sum_range_add]
    congr 1
    exact sum_congr rfl (fun i _ => by rw [show n+1+i=n+(i+1) from by omega])
  induction t with
  | zero => simpa [inclusiveSum,before] using (sub_eq_zero.mpr (by simpa using multF 0))
  | succ b ih =>
    rw [Nat.mul_succ,extendSum,extendSum L G b 1,sum_range_one,Nat.zero_add,sum_range_succ (f:=fun b =>
      before L (b+1)*G (b+1)*(before U (p*(b+1))-1)),sum_range_succ (f:=fun b =>
      before L (b+1)*∑ j ∈ range p,before U (p*b+j)*V (p*b+j))]
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have inner : (∑ j ∈ range p,before H (p*b+(j+1))*F (p*b+(j+1)))=
        before H (p*(b+1))*G (b+1)+before L (b+1)*∑ j ∈ range p,before U (p*b+j)*V (p*b+j) := by
      conv_lhs => rw [hn,sum_range_succ,←hn]
      conv_rhs => arg 2; arg 2; rw [hn,sum_range_succ',←hn]
      simp only [unit0,mul_zero,add_zero]
      rw [mul_sum,show p*b+(n+1)=p*(b+1) from by rw [Nat.mul_succ]; omega,multF,add_comm]
      congr 1
      apply sum_congr rfl
      intro i hi
      have lt : i+1 < p := by have := mem_range.mp hi; omega
      rw [(split_prefix pos H L U mult neutral unit b).2 _ (Nat.succ_pos _) lt,unitF b _ (Nat.succ_pos _) lt]
      ring
    rw [inner,(split_prefix pos H L U mult neutral unit (b+1)).1]
    linear_combination (norm := ring) ih

#print axioms partition_difference
end AperyTowerTriangular
