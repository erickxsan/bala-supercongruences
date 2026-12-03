import AperyInputDigit
import AperySecondUniform
import AperySecondBlocks

namespace AperySecondScalar
open Finset PowerSeries AperyReflection AperyDiagonal AperyExpTransport AperyBernoulli OeisA363986Part23
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime]

def digitWeight (s : Bool) (j : ℕ) : ℤ := j*(if s then (BN (j-1):ℤ) else -(BN j:ℤ))
def primitiveSum (s : Bool) (M : ℕ) : ℤ :=
  ∑ j ∈ range M, (input s (M-j):ℤ)*digitWeight s j

theorem primitive_digit (hp : 7≤p) (s : Bool) (j : ℕ) :
    pDvdRat p 4 (coeff j (primitive p s)-correction p*digitWeight s j) := by
  by_cases hj : j=0
  · simp [hj,primitive,digitWeight,pDvdRat_zero]
  by_cases h : p∣j
  · have hv : 1≤padicValNat p j := (padicValNat_dvd_iff_le hj).mp (by simpa using h)
    have dj : (p:ℤ)^1∣digitWeight s j := by
      rw [pow_one]; exact dvd_mul_of_dvd_left (by exact_mod_cast h : (p:ℤ)∣(j:ℤ)) _
    exact pDvdRat_sub (pDvdRat_mono (by omega) (primitive_bound hp s j))
      (pDvdRat_mul (correction_bound hp) (pDvdRat_of_int _ dj))
  · have I := pDvdRat_inv_nat (Nat.pos_of_ne_zero hj) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr h)
    have eq := pDvdRat_mul (AperySigned.input_digit hp s j (Nat.pos_of_ne_zero hj)) (pDvdRat_pow I 2)
    convert eq using 1
    have jn : (j:ℚ)≠0 := by exact_mod_cast hj
    cases s <;> simp only [primitive,coeff_mk,digitWeight,Bool.false_eq_true,if_false,if_true,
      Int.cast_mul,Int.cast_natCast,Int.cast_neg] <;> field_simp <;> ring

theorem primitive_convolution (hp : 7≤p) (s : Bool) (M : ℕ) :
    pDvdRat p 4 (coeff M (inputSeries s*primitive p s)-correction p*primitiveSum s M) := by
  rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ]
  simp only [Nat.sub_self,inputSeries,coeff_mk,if_true,mul_zero,add_zero]
  have h := pDvdRat_sum (s:=range M) (fun i _ => pDvdRat_mul (primitive_digit hp s i)
    (pDvdRat_of_int_zero p (input s (M-i):ℤ)))
  convert h using 1
  simp only [primitiveSum,Int.cast_sum,Int.cast_mul,Int.cast_natCast,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl; intro i hi
  rw [if_neg (by have := mem_range.mp hi; omega : M-i≠0)]
  ring

private theorem digit_pair (hp : 7≤p) (s : Bool) (i : ℕ) (hi : i<p-1) :
    (5:ZMod p)*input s (p-1-i)*digitWeight s (i+1) =
      (if s then (i+1 : ZMod p)*(-1)^(i+1)*b p i*(2*b p (i+1)-b p i)
       else (i+1 : ZMod p)*(-1)^(i+1)*b p (i+1)*(b p (i+1)+2*b p i)) := by
  have a := reflection (p:=p) (by omega : 5≤p) i (by omega)
  have b := reflection (p:=p) (by omega : 5≤p) (i+1) (by omega)
  have e : p-1-(i+1)+1=p-1-i := by omega
  cases s with
  | true =>
    have h := plus (p:=p) (p-1-(i+1)); rw [e,a,b] at h
    rw [h]; simp only [digitWeight,if_true,Nat.add_one_sub_one,Int.cast_mul,Int.cast_natCast,Nat.cast_add_one,
      Int.cast_add,Int.cast_one,pow_succ (-1:ZMod p),AperyReflection.b]; push_cast; ring
  | false =>
    have h := minus (p:=p) (p-1-(i+1)); rw [e,a,b] at h
    rw [h]; simp only [digitWeight,Bool.false_eq_true,if_false,Int.cast_mul,Int.cast_natCast,Int.cast_neg,Nat.cast_add_one,
      Int.cast_add,Int.cast_one,pow_succ (-1:ZMod p),AperyReflection.b]; push_cast; ring

theorem primitive_scalar (hp : 7≤p) (s : Bool) (h : ℕ) :
    10*(primitiveSum s (p*h):ZMod p) = (if s then D p else -D p)*convolution p h := by
  let term (i : ℕ) : ZMod p := input s (p*h-i)*(digitWeight s i:ℤ)
  have block (t : ℕ) (ht : t<h) :
      10*(∑ j ∈ range p,term (p*t+j)) =
      (if s then D p else -D p)*(b p t*b p (h-1-t)) := by
    have decomp := Nat.add_sub_of_le (show t+1≤h by omega)
    have split (j : ℕ) (hj : j<p-1) : p*h-(p*t+(j+1))=p*(h-1-t)+(p-1-j) := by
      have hh : h=(t+1)+(h-1-t) := by omega
      have en : p*h=p*t+p+p*(h-1-t) := by conv => lhs; rw [hh,Nat.mul_add,Nat.mul_succ]
      omega
    have unit (j : ℕ) (hj : j<p-1) :
        5*term (p*t+(j+1))= (b p t*b p (h-1-t))*(5*input s (p-1-j)*digitWeight s (j+1)) := by
      have eq := AperyLucas.input_lucas (p:=p) s (h-1-t) (p-1-j) (by omega) (by omega)
      have F (m : ℕ) : AperyLucas.F p m m m=b p m := by simp [AperyLucas.F,AperyLucas.term,b,BN,pow_two]
      rw [F] at eq
      simp only [term,split j hj,eq,digitWeight,Int.cast_mul,Int.cast_ite,Int.cast_natCast,Int.cast_neg,
        show p*t+(j+1)-1=p*t+j by omega,Nat.add_one_sub_one]
      have idx : ((p*t+(j+1):ℕ):ZMod p)=((j+1:ℕ):ZMod p) := by simp
      rw [idx]
      have left := b_lucas (p:=p) t j (by omega)
      have right := b_lucas (p:=p) t (j+1) (by omega)
      simp only [b] at left right ⊢
      rw [left,right]
      cases s <;> simp <;> ring
    have zero : term (p*t)=0 := by simp [term,digitWeight]
    conv => lhs; arg 2; arg 1; rw [← Nat.sub_add_cancel (Fact.out : p.Prime).pos]
    rw [sum_range_succ']; simp only [Nat.add_zero,zero,add_zero]
    rw [show (10:ZMod p)=2*5 by norm_num,mul_assoc,Finset.mul_sum]
    have eq := sum_congr (s₁:=range (p-1)) rfl (fun j hj => unit j (mem_range.mp hj))
    rw [eq,←mul_sum]
    have digit := sum_congr (s₁:=range (p-1)) rfl (fun j hj => digit_pair hp s j (mem_range.mp hj))
    rw [digit]
    cases s <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
      first | linear_combination (b p t*b p (h-1-t))*(weighted_sums hp).1 | linear_combination (b p t*b p (h-1-t))*(weighted_sums hp).2
  simp only [primitiveSum,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  change 10*(∑ i ∈ range (p*h),term i)=_
  rw [AperyLucas.rectangles,mul_sum,convolution,mul_sum]
  exact sum_congr rfl (fun t ht => block t (mem_range.mp ht))

#print axioms primitive_digit
#print axioms primitive_convolution
#print axioms primitive_scalar
end AperySecondScalar

