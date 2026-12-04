import AperyTowerTree

namespace AperyTowerMatrix
open Finset Matrix Fractions OeisA363986Part23 AperyBernoulli

theorem pairedM_transpose {p k r : ℕ} {A B : M ℚ} (u : PairedM p k r A B) :
    PairedM p k r A.transpose B.transpose := fun i j => u j i

theorem pairedM_sum {ι : Type*} {S : Finset ι} {p k r : ℕ} {A B : ι → M ℚ}
    (h : ∀ i ∈ S, PairedM p k r (A i) (B i)) :
    PairedM p k r (∑ i ∈ S,A i) (∑ i ∈ S,B i) := by
  intro i j
  simp only [Matrix.sum_apply]
  exact paired_sum (fun l hl => h l hl i j)

theorem pairedM_zero (p k r : ℕ) : PairedM p k r 0 0 := fun _ _ => paired_zero .. 

theorem pairedM_relax {p k r s : ℕ} {A B : M ℚ} (le : s≤r) (h : PairedM p k r A B) :
    PairedM p k s A B := fun i j =>
  ⟨pDvdRat_mono le (h i j).1,pDvdRat_mono (Nat.add_le_add_right le k) (h i j).2⟩

private theorem row_integral {p : ℕ} [Fact p.Prime] (hp : 7≤p) (s : Bool) (i : Fin 2) :
    pDvdRat p 0 (inputRow s i) := by
  have inv := pDvdRat_inv_nat (p:=p) (d:=5) (by decide) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0<5) (by omega : 5<p)))
  have two := pDvdRat_mul (pDvdRat_of_int_zero p 2) inv
  cases s <;> fin_cases i <;> norm_num [inputRow,div_eq_mul_inv] at * <;>
    first | exact inv | exact two | exact pDvdRat_neg inv

def sandwich (A B C : M ℚ) := (A.transpose*B*C)

theorem sandwich_pair {p k x y z : ℕ} {A B C D E F : M ℚ}
    (a : PairedM p k x A B) (b : PairedM p k y C D) (c : PairedM p k z E F) :
    PairedM p k (x+y+z) (sandwich A C E) (sandwich B D F) :=
  pairedM_mul (pairedM_mul (pairedM_transpose a) b) c

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem child_close {r x y : ℕ} (h : (p:ℤ)^r ∣ (y:ℤ)-x) (i : ℕ) :
    (p:ℤ)^(r+1)∣((p*y+i:ℕ):ℤ)-((p*x+i:ℕ):ℤ) := by
  obtain ⟨v,hv⟩ := h
  refine ⟨v,?_⟩
  push_cast
  rw [pow_succ']
  linear_combination (norm := ring) (p:ℤ)*hv

theorem boundary_pair (hp : 7≤p) (s : Bool) (a i : ℕ) (il : i < p) {r b d B D : ℕ}
    (hb : (p:ℤ)^r∣(B:ℤ)-b) (hd : (p:ℤ)^r∣(D:ℤ)-d) :
    PairedM p (r+1) 0 (boundaryMatrix s p a b d i) (boundaryMatrix s p a B D i) ∧
    PairedM p (r+1) (3*(a+1)) (boundaryMatrix s p (a+1) b d i-boundaryMatrix s p a b d i)
      (boundaryMatrix s p (a+1) B D i-boundaryMatrix s p a B D i) := by
  by_cases z : i=0
  · simp only [z,boundaryMatrix,if_true,sub_self]
    exact ⟨pairedM_zero p _ _,pairedM_zero p _ _⟩
  have pos : 0 < i := Nat.pos_of_ne_zero z
  have stop : p-i < p := by omega
  have units := paired_mul (digit_inv_pair hd (by omega : 0 < p-i) stop) (digit_inv_pair hb pos il)
  have mat : PairedM p (r+1) 0 (vecMulVec (inputRow s) (inputRow s)) (vecMulVec (inputRow s) (inputRow s)) :=
    fun j l => paired_const (pDvdRat_mul (row_integral hp s j) (row_integral hp s l))
  obtain ⟨ab,db⟩ := prefix_pair hp a hb i il
  obtain ⟨ad,dd⟩ := prefix_pair hp a hd (p-i) stop
  have Hb := (prefix_pair hp (a+1) hb i il).1
  simp only [boundaryMatrix,if_neg z,_root_.mul_inv_rev,←smul_sub]
  constructor
  · exact pairedM_scale units (sandwich_pair ab mat ad)
  · have split (b d : ℕ) : (digitPrefix p (a+1) b i).transpose*vecMulVec (inputRow s) (inputRow s)*digitPrefix p (a+1) d (p-i)-
        (digitPrefix p a b i).transpose*vecMulVec (inputRow s) (inputRow s)*digitPrefix p a d (p-i) =
        sandwich (digitPrefix p (a+1) b i) (vecMulVec (inputRow s) (inputRow s)) (digitPrefix p (a+1) d (p-i)-digitPrefix p a d (p-i))+
        sandwich (digitPrefix p (a+1) b i-digitPrefix p a b i) (vecMulVec (inputRow s) (inputRow s)) (digitPrefix p a d (p-i)) := by
        simp only [sandwich,transpose_sub,Matrix.sub_mul,Matrix.mul_sub]
        abel
    rw [split,split]
    simpa only [Nat.zero_add] using pairedM_scale (t:=3*(a+1)) units (pairedM_add
      (by simpa only [Nat.zero_add] using sandwich_pair Hb mat dd)
      (by simpa only [Nat.add_zero] using sandwich_pair db mat ad))

/-- Every one-scale block has an integral bilinear matrix after multiplying by
the square of its length. Proper offsets give two extra factors of p. -/
theorem tree_pair (hp : 7≤p) (s : Bool) (a : ℕ) {r b d B D : ℕ}
    (hb : (p:ℤ)^r∣(B:ℤ)-b) (hd : (p:ℤ)^r∣(D:ℤ)-d) :
    PairedM p (r+1) 2 (tree s p a b d) (tree s p a B D) := by
  induction a generalizing r b d B D with
  | zero => exact pairedM_zero p _ _
  | succ a ih =>
    rw [tree,tree]
    apply pairedM_scale (r:=2) (t:=0) (paired_const (prime_power (p:=p) 2))
    apply pairedM_sum
    intro i hi
    have il := mem_range.mp hi
    have jl : p-1-i < p := by omega
    have c := ih (child_close hb i) (child_close hd (p-1-i))
    have mid : PairedM p (r+1) 0 (tree s p a (p*b+i) (p*d+(p-1-i))) (tree s p a (p*B+i) (p*D+(p-1-i))) :=
      fun j l => ⟨pDvdRat_mono (by decide : 0≤2) (c j l).1,
        pDvdRat_mono (by omega : 0+(r+1)≤2+(r+1+1)) (c j l).2⟩
    exact pairedM_add (sandwich_pair (prefix_pair hp a hb i il).1 mid (prefix_pair hp a hd _ jl).1)
      (boundary_pair hp s a i il hb hd).1

#print axioms tree_pair
end AperyTowerMatrix
