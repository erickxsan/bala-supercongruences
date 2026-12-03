import AperyLiftTerms
import Mathlib.RingTheory.Ideal.Operations

namespace AperyLiftWeights
open Finset AperyVariation AperyContiguous AperyEndpoint
variable {R : Type*} [CommRing R]

def block (J : ℕ → R) (x : R) (n : ℕ) := ∏ i ∈ range n, (1+x*J i)
def H (J : ℕ → R) (n : ℕ) := ∑ i ∈ range n, J i

theorem scaled_rising (J : ℕ → R) (x : R) (n : ℕ)
    (hJ : ∀ i<n, (i+1:R)*J i=1) :
    rising (1+x) n=(n.factorial:R)*block J x n := by
  induction n with
  | zero => simp [rising,block]
  | succ n ih =>
    rw [rising_succ,ih (fun i hi => hJ i (by omega)),Nat.factorial_succ,Nat.cast_mul]
    simp only [block,prod_range_succ,Nat.cast_add,Nat.cast_one]
    linear_combination (norm := ring) -((n.factorial:R)*x*(∏ j ∈ range n, (1+x*J j)))*hJ n (by omega)

theorem bin_block (J : ℕ → R) (N k : ℕ) (hJ : ∀ i<k, (i+1:R)*J i=1) :
    bin R N k = block J (-((N:R)+1)) k := by
  induction k with
  | zero => simp [bin,block]
  | succ i ih =>
    have b := bin_next (R:=R) N i
    rw [block,prod_range_succ]
    change _ = block J _ i * _
    rw [← ih (fun j hj => hJ j (by omega))]
    linear_combination (norm := ring) J i*b-(bin R N (i+1)-bin R N i)*hJ i (by omega)

/-- The rising factorials and the binomial factor of f_(i+1),
with all scalar factorials canceled. -/
theorem raw_denominator (N i : ℕ) (a b d e : R) (I J : ℕ → R)
    (hJ : ∀ j < i+1, (j+1:R)*J j=1) (hI : den d e (i+1)*I (i+1)=1) :
    let m := (N:R)+1
    let D := block J d (i+1)*block J e (i+1)
    let P := block J (-m) (i+1)*block J (m+a) i*block J (m+b) i
    raw N a b I (i+1)*D=(m+a)*(m+b)*(J i)^2*P := by
  intro m D P
  have hj : ∀ j < i, (j+1:R)*J j=1 := fun j h => hJ j (by omega)
  have fact : (i.factorial:R)^2*I (i+1)*D=(J i)^2 := by
    dsimp only [den] at hI
    rw [scaled_rising J d _ hJ,scaled_rising J e _ hJ,Nat.factorial_succ,Nat.cast_mul] at hI
    push_cast at hI
    dsimp only [D]
    linear_combination (norm := ring)
      (J i)^2*hI - ((i.factorial:R)^2*I (i+1)*block J d (i+1)*block J e (i+1))*
        ((i+1:R)*J i+1)*hJ i (by omega)
  dsimp only [raw]
  rw [bin_block J _ _ hJ,rising_head,rising_head,scaled_rising J _ _ hj,scaled_rising J _ _ hj]
  dsimp only [P,m] at *
  linear_combination (norm := ring)
    ((N:R)+1+a)*(N+1+b)*block J (-(N+1:R)) (i+1)*block J ((N:R)+1+a) i*block J ((N:R)+1+b) i*fact

/-- A weighted first-order expansion. Membership of the linear term in the
ideal allows two expansions to be multiplied when q kills its square. -/
structure Linear (I : Ideal R) (q x l : R) : Prop where
  mem : l∈I
  eqn : q*x=q*(1+l)

theorem Linear.mul {I : Ideal R} {q x y l k : R}
    (ann : ∀ a∈I, ∀ b∈I, q*a*b=0) (hx : Linear I q x l) (hy : Linear I q y k) :
    Linear I q (x*y) (l+k) := by
  refine ⟨I.add_mem hx.mem hy.mem,?_⟩
  linear_combination (norm := ring) y*hx.eqn+(1+l)*hy.eqn+ann l hx.mem k hy.mem

theorem linear_block (I : Ideal R) {q x : R} (ann : ∀ a∈I, ∀ b∈I, q*a*b=0)
    (hx : x∈I) (J : ℕ → R) (n : ℕ) : Linear I q (block J x n) (x*H J n) := by
  induction n with
  | zero => simp [block,H]; exact ⟨I.zero_mem,by ring⟩
  | succ n ih =>
    have h : Linear I q (1+x*J n) (x*J n) := ⟨I.mul_mem_right _ hx,rfl⟩
    convert Linear.mul ann ih h using 1
    · exact prod_range_succ ..
    · simp [H,sum_range_succ,mul_add]

theorem weighted_term (N i : ℕ) (a b d e W : R) (I J : ℕ → R) (M : Ideal R)
    (hm : (N:R)+1∈M) (ha : a∈M) (hb : b∈M) (hd : d∈M) (he : e∈M)
    (hJ : ∀ j < i+1, (j+1:R)*J j=1) (hI : den d e (i+1)*I (i+1)=1)
    (ann : ∀ x∈M, ∀ y∈M, W*((N:R)+1+a)*(N+1+b)*x*y=0) :
    let m := (N:R)+1
    W*raw N a b I (i+1)=W*(m+a)*(m+b)*(J i)^2*
      (1+(2*m+a+b)*H J i-(m+d+e)*H J (i+1)) := by
  intro m
  let q := W*(m+a)*(m+b)
  let D := block J d (i+1)*block J e (i+1)
  let P := block J (-m) (i+1)*block J (m+a) i*block J (m+b) i
  let lp := -m*H J (i+1)+(m+a)*H J i+(m+b)*H J i
  let ld := d*H J (i+1)+e*H J (i+1)
  have an : ∀ x∈M, ∀ y∈M, q*x*y=0 := ann
  have pn : Linear M q P lp := Linear.mul an (Linear.mul an
    (linear_block M an (M.neg_mem hm) J _) (linear_block M an (M.add_mem hm ha) J _))
    (linear_block M an (M.add_mem hm hb) J _)
  have dn : Linear M q D ld := Linear.mul an (linear_block M an hd J _) (linear_block M an he J _)
  have unit : IsUnit D := by
    dsimp only [D]
    have eq := hI
    dsimp only [den] at eq
    rw [scaled_rising J _ _ hJ,scaled_rising J _ _ hJ] at eq
    apply isUnit_iff_exists_inv.mpr
    refine ⟨((i+1).factorial:R)^2*I (i+1),?_⟩
    linear_combination (norm := ring) eq
  have c : Linear M q (1+(lp-ld)) (lp-ld) := ⟨M.sub_mem pn.mem dn.mem,rfl⟩
  have de := (Linear.mul an dn c).eqn
  have pe := pn.eqn
  have denEq := raw_denominator N i a b d e I J hJ hI
  change raw N a b I (i+1)*D=(m+a)*(m+b)*(J i)^2*P at denEq
  have corr : 1+(2*m+a+b)*H J i-(m+d+e)*H J (i+1)=1+(lp-ld) := by dsimp [lp,ld]; ring
  rw [corr]
  apply unit.mul_right_cancel
  change q*(D*(1+(lp-ld)))=q*(1+(ld+(lp-ld))) at de
  change q*P=q*(1+lp) at pe
  linear_combination (norm := ring) W*denEq + (J i)^2*(pe-de)

#print axioms weighted_term
end AperyLiftWeights
