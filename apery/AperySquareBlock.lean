import AperyResidueTwo

namespace AperySquareBlock
open Finset AperyReflection
variable {p : ℕ} [Fact p.Prime]

def linear {R : Type*} [CommRing R] (s : Bool) (x y : R) := if s then x+2*y else 2*x-y
def C5 (p : ℕ) (s : Bool) (z : ℤ) : ModTwo p := linear s (B2 p z) (B2 p (z-1))
noncomputable def slope5 (p : ℕ) (s : Bool) (i : ℕ) : ModTwo p := linear s (slope p (i+1)) (slope p i)

theorem c5_nat (s : Bool) (j : ℕ) (hj : 0<j) :
    C5 p s j=5*(AperyDiagonal.input s j:ModTwo p) := by
  have q := AperyInputs.linear_input (j-1) s
  rw [Nat.sub_add_cancel hj] at q
  have b (i : ℕ) : AperyInputs.B i=(BN i:ℚ) := by simp [AperyInputs.B,BN]
  simp only [b] at q
  have h : (5:ℤ)*(AperyDiagonal.input s j:ℤ)=linear s (BN j:ℤ) (BN (j-1):ℤ) := by
    apply (Int.cast_injective (α:=ℚ))
    cases s <;> simp [linear] at q ⊢ <;> linarith
  have e := congrArg (Int.cast : ℤ → ModTwo p) h
  rw [C5,B2,B2,show (j:ℤ)-1=((j-1:ℕ):ℤ) by omega,bilateral_nat,bilateral_nat]
  cases s <;> simpa [linear] using e.symm

theorem c5_transport (hp : 7≤p) (s : Bool) (t : ℤ) (i : ℕ) (hi : i+1<p) :
    C5 p s ((p:ℤ)*t+(i+1:ℕ))=
      B2 p t*(C5 p s (i+1:ℕ)+(p:ModTwo p)*t*slope5 p s i) := by
  simp only [C5,slope5,show (p:ℤ)*t+(i+1:ℕ)-1=p*t+i by push_cast; ring,
    show ((i+1:ℕ):ℤ)-1=(i:ℤ) by push_cast; ring,digit_transport hp t (i+1) hi,digit_transport hp t i (by omega)]
  cases s <;> simp [linear] <;> ring

private theorem eps2 : (p:ModTwo p)^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]

private theorem shift_square {a : ModTwo p} (hu : IsUnit a) (x : ModTwo p) :
    ((a+p*x)⁻¹)^2=(a⁻¹)^2-2*(p:ModTwo p)*x*(a⁻¹)^3 := by
  let q := (p:ModTwo p)*x
  have q2 : q^2=0 := by dsimp [q]; rw [mul_pow,eps2,zero_mul]
  have ha := ZMod.mul_inv_of_unit a hu
  have hi : (a+q)*(a⁻¹-q*(a⁻¹)^2)=1 := by
    linear_combination (norm := ring) (1-q*a⁻¹)*ha-(a⁻¹)^2*q2
  have h := isUnit_iff_exists_inv.mpr ⟨_,hi⟩
  have equ : (a+q)⁻¹=a⁻¹-q*(a⁻¹)^2 := h.mul_left_cancel ((ZMod.mul_inv_of_unit _ h).trans hi.symm)
  rw [show 2*(p:ModTwo p)*x=2*q by dsimp [q]; ring]
  change ((a+q)⁻¹)^2=(a⁻¹)^2-2*q*(a⁻¹)^3
  rw [equ]
  linear_combination (norm := ring) (a⁻¹)^4*q2

private theorem reflected_kernel {a b : ModTwo p} (ha : IsUnit a) (hb : IsUnit b)
    (hs : a+b=p) (n : ℕ) : (p:ModTwo p)*(b⁻¹)^n = p*(-a⁻¹)^n := by
  have hu := ha.mul hb
  have initial : (p:ModTwo p)*b⁻¹=p*(-a⁻¹) := by
    apply hu.mul_left_cancel
    have u := ZMod.mul_inv_of_unit _ ha
    have v := ZMod.mul_inv_of_unit _ hb
    have eq : (p:ModTwo p)*(a+b)=0 := by rw [hs,←pow_two,eps2]
    linear_combination (norm := ring) (p:ModTwo p)*a*v+(p:ModTwo p)*b*u+eq
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ b⁻¹,pow_succ (-a⁻¹)]
    linear_combination (norm := ring) b⁻¹*ih+(-a⁻¹)^n*initial

noncomputable def baseKernel (p : ℕ) (s : Bool) : ModTwo p :=
  ∑ i ∈ range (p-1), C5 p s (i+1:ℕ)*C5 p s (-((i+1:ℕ):ℤ))*(((i+1:ℕ):ModTwo p)⁻¹)^2

/-- Replacement of a full pair of Apéry blocks by the bilateral block at zero. -/
theorem block_pair (hp : 7≤p) (s : Bool) (t u : ℤ) (ht : (p:ℤ)∣t+u+1) :
    (∑ i ∈ range (p-1), C5 p s ((p:ℤ)*t+(i+1:ℕ))*C5 p s ((p:ℤ)*u+(p-1-i:ℕ))*
      (((p:ModTwo p)*t+(i+1:ℕ))⁻¹)^2)=B2 p t*B2 p u*baseKernel p s := by
  let m := p-1
  let j (i : ℕ) := i+1
  let r (i : ℕ) := m-1-i
  let A (i : ℕ) := C5 p s (j i)
  let D (i : ℕ) := slope5 p s i
  let I (i : ℕ) := ((j i:ModTwo p)⁻¹)
  let q := (p:ModTwo p)
  have q2 : q^2=0 := eps2
  have pu : q*(u:ModTwo p) = -q*(t+1) := by
    obtain ⟨k,e⟩ := ht
    have eq := congrArg (Int.cast : ℤ → ModTwo p) e
    push_cast at eq
    linear_combination (norm := ring) q*eq+(k:ModTwo p)*q2
  have rid (i : ℕ) (hi : i < m) : j (r i)=p-1-i := by dsimp [j,r,m] at *; omega
  have ii (i : ℕ) (hi : i < m) := small_unit (p:=p) (j i) (Nat.succ_pos i) (by dsimp [j,m] at *; omega)
  have RR (i : ℕ) (hi : i < m) : r (r i)=i := by dsimp [r]; omega
  have lt (i : ℕ) (hi : i < m) : r i < m := by dsimp [r]; omega
  have ref (i : ℕ) (hi : i < m) (n : ℕ) : q*(I (r i))^n=q*(-I i)^n := by
    apply reflected_kernel (ii i hi) (ii _ (lt i hi))
    change ((j i:ℕ):ModTwo p)+(j (r i):ℕ)=p
    rw [←Nat.cast_add,rid i hi]
    congr 1; dsimp [j,m] at *; omega
  let diff (i : ℕ) := q*(D i*A (r i)-A i*D (r i))*(I i)^2-2*q*A i*A (r i)*(I i)^3
  have neg (i : ℕ) (hi : i < m) : diff (r i) = -diff i := by
    dsimp only [diff]
    rw [RR i hi]
    linear_combination (norm := ring)
      (D (r i)*A i-A (r i)*D i)*(ref i hi 2)-2*A (r i)*A i*(ref i hi 3)
  have vanish : ∑ i ∈ range m,diff i=0 := by
    have h := sum_range_reflect diff m
    have e := sum_congr (s₁:=range m) rfl (fun i hi => neg i (mem_range.mp hi))
    change (∑ i ∈ range m,diff (r i))=_ at h
    rw [e,sum_neg_distrib] at h
    have u2 := small_unit (p:=p) 2 (by decide) (by omega)
    apply u2.mul_left_cancel
    linear_combination -h
  have base (i : ℕ) (hi : i < m) :
      C5 p s (-((j i:ℕ):ℤ))=A (r i)-q*D (r i) := by
    have e := c5_transport hp s (-1) (r i) (by dsimp [j,r,m] at *; omega)
    have eq : (p:ℤ)*(-1)+(r i+1:ℕ)= -((j i:ℕ):ℤ) := by
      have h : j i+(r i+1)=p := by dsimp [j,r,m] at *; omega
      have z := congrArg (Nat.cast : ℕ → ℤ) h; push_cast at *; dsimp [j] at *; omega
    rw [eq] at e
    have c : B2 p (-1)=1 := by
      have z : bilateral (-1)=1 := by decide +kernel
      simp [B2,z]
    simpa [A,D,q,j,c,sub_eq_add_neg] using e
  have pair (i : ℕ) (hi : i < m) :
      C5 p s ((p:ℤ)*t+(j i:ℕ))*C5 p s ((p:ℤ)*u+(p-1-i:ℕ))*(((p:ModTwo p)*t+(j i:ℕ))⁻¹)^2 =
      B2 p t*B2 p u*(A i*C5 p s (-((j i:ℕ):ℤ))*(I i)^2+(t:ModTwo p)*diff i) := by
    have h1 := c5_transport hp s t i (by dsimp [m] at *; omega)
    have h2 := c5_transport hp s u (r i) (by dsimp [r,m] at *; omega)
    change C5 p s (_+(j i:ℕ))=B2 p t*(A i+q*t*D i) at h1
    change C5 p s (_+(j (r i):ℕ))=B2 p u*(A (r i)+q*u*D (r i)) at h2
    rw [←rid i hi,h1,h2,base i hi,add_comm ((p:ModTwo p)*t),shift_square (ii i hi)]
    change _*( (I i)^2-2*q*t*(I i)^3)=_
    rw [pu]
    dsimp only [diff]
    ring_nf
    simp [q2,show q^3=0 by rw [pow_succ,q2,zero_mul]]
  change (∑ i ∈ range m, _)=_
  rw [sum_congr rfl (fun i hi => pair i (mem_range.mp hi)),←mul_sum,sum_add_distrib,←mul_sum,vanish,mul_zero,add_zero]
  rfl

#print axioms block_pair
end AperySquareBlock

