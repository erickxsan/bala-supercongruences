import AperySquareBlock
import AperyHeightTwoReduction

namespace AperyLogBlocks
open Finset PowerSeries AperySquareBlock AperyReflection AperyDiagonal AperyExpTransport OeisA363986Part23
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime]

def numerator (i : ℕ) : ℤ := (-1:ℤ)^(i+1)*(2*(BN (i+1):ℤ)^2+3*(BN (i+1):ℤ)*BN i-2*(BN i:ℤ)^2)
def liftedT (p : ℕ) : ℚ := ∑ i ∈ range (p-1), (numerator i:ℚ)*(((i+1:ℕ):ℚ)⁻¹)^2
def sign (s : Bool) : ℤ := if s then 1 else -1
def convZ (k : ℕ) : ℤ := ∑ t ∈ range k, (BN t:ℤ)*BN (k-1-t)

private theorem base_eq (s : Bool) (i : ℕ) : C5 p s (i+1:ℕ)*C5 p s (-((i+1:ℕ):ℤ))=
    (sign s:ModTwo p)*(numerator i:ModTwo p) := by
  have a : B2 p (-((i+1:ℕ):ℤ))=(-1:ModTwo p)^i*BN i := by
    change ((bilateral (Int.negSucc i):ℤ):ModTwo p)=_
    simp [bilateral]
  have b : B2 p (-((i+1:ℕ):ℤ)-1)=(-1:ModTwo p)^(i+1)*BN (i+1) := by
    rw [show -((i+1:ℕ):ℤ)-1= -((i+1+1:ℕ):ℤ) by push_cast; ring]
    change ((bilateral (Int.negSucc (i+1)):ℤ):ModTwo p)=_
    simp [bilateral]
  rw [C5,C5,a,b,show ((i+1:ℕ):ℤ)-1=(i:ℤ) by push_cast; ring]
  have bp : B2 p ((i+1:ℕ):ℤ)=(BN (i+1):ModTwo p) := by simp only [B2,bilateral_nat,Int.cast_natCast]
  have bi : B2 p (i:ℤ)=(BN i:ModTwo p) := by simp only [B2,bilateral_nat,Int.cast_natCast]
  rw [bp,bi]
  cases s <;> simp [sign,linear,numerator,pow_succ] <;> ring

theorem base_rep (s : Bool) : AperyResidueTwo.Rep p (sign s*liftedT p) (baseKernel p s) := by
  have e (i : ℕ) (hi : i∈range (p-1)) := AperyResidueTwo.mul
    (AperyResidueTwo.mul (AperyResidueTwo.int (p:=p) (sign s)) (AperyResidueTwo.int (numerator i)))
    (AperyResidueTwo.pow (AperyResidueTwo.inv (p:=p) (i+1) (Nat.not_dvd_of_pos_of_lt (by omega)
      (by have := mem_range.mp hi; omega))) 2)
  convert AperyResidueTwo.sum _ e using 1
  · rw [liftedT,mul_sum]; apply sum_congr rfl; intro i _; ring
  · simp only [baseKernel,base_eq]

noncomputable def L5 (p : ℕ) (s : Bool) (i : ℕ) : ModTwo p :=
  if p∣i then 0 else C5 p s i*(i:ModTwo p)⁻¹

private theorem L5_rep (s : Bool) (i : ℕ) :
    AperyResidueTwo.Rep p (5*coeff i (unitLog p s)) (L5 p s i) := by
  by_cases hi : p∣i
  · simpa [L5,unitLog,hi] using (AperyResidueTwo.zero (p:=p))
  have nz : 0 < i := Nat.pos_of_ne_zero (fun e => hi (e ▸ dvd_zero _))
  rw [L5,if_neg hi,c5_nat s i nz]
  convert AperyResidueTwo.mul (AperyResidueTwo.mul (AperyResidueTwo.nat (p:=p) 5) (AperyResidueTwo.nat (input s i)))
    (AperyResidueTwo.inv i hi) using 1
  all_goals simp [unitLog,hi,div_eq_mul_inv,mul_assoc]

private theorem neg_inv {a : ModTwo p} (h : IsUnit a) : (-a)⁻¹ = -a⁻¹ := by
  apply h.neg.mul_left_cancel
  rw [ZMod.mul_inv_of_unit _ h.neg,neg_mul_neg,ZMod.mul_inv_of_unit _ h]

theorem square_blocks (hp : 7≤p) (s : Bool) (h : ℕ) :
    pDvdRat p 2 (25*coeff (p*(p*h)) (unitLog p s^2)+sign s*liftedT p*convZ (p*h)) := by
  let M := p*h
  let N := p*M
  let V (k : ℕ) := L5 p s k*L5 p s (N-k)
  have left : AperyResidueTwo.Rep p (25*coeff N (unitLog p s^2)) (∑ k ∈ range N, V k) := by
    have q := AperyResidueTwo.sum (range (N+1)) (fun k _ => AperyResidueTwo.mul (L5_rep (p:=p) s k) (L5_rep s (N-k)))
    convert q using 1
    · rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
      apply sum_congr rfl; intro k _; ring
    · rw [sum_range_succ]; simp [V,L5]
  have right := AperyResidueTwo.mul (base_rep (p:=p) s) (AperyResidueTwo.int (convZ M))
  have paired (t : ℕ) (ht : t<M) : ∑ j ∈ range p,V (p*t+j)=
      -(B2 p (t:ℕ)*B2 p (M-1-t:ℕ)*baseKernel p s) := by
    let u := M-1-t
    have tu : t+u+1=M := by dsimp [u]; omega
    have comp (j : ℕ) (hj : j<p) : N-(p*t+(j+1))=p*u+(p-1-j) := by
      have eq : N=p*t+p*u+p := by dsimp [N]; rw [←tu]; ring
      have tu' := Nat.mul_le_mul_left p (show t≤M by omega)
      omega
    have scale : ((N:ℕ):ModTwo p)=0 := by
      change ((p*(p*h):ℕ):ModTwo p)=0
      rw [show p*(p*h)=p^2*h by ring,Nat.cast_mul,ZMod.natCast_self,zero_mul]
    have one (i : ℕ) (hi : i∈range (p-1)) : V (p*t+(i+1)) =
        -(C5 p s ((p:ℤ)*(t:ℕ)+(i+1:ℕ))*C5 p s ((p:ℤ)*(u:ℕ)+(p-1-i:ℕ))*
         (((p:ModTwo p)*(t:ℕ)+(i+1:ℕ))⁻¹)^2) := by
      have ij := mem_range.mp hi
      let k := p*t+(i+1)
      have H : ¬p∣k := fun e => Nat.not_dvd_of_pos_of_lt (by omega) (by omega : i+1<p)
        ((Nat.dvd_add_iff_right (dvd_mul_right p t)).mpr e)
      have le : k≤N := by
        have hh := Nat.mul_le_mul_left p (show t+1≤M by omega)
        dsimp [k,N]; rw [Nat.mul_succ] at hh; omega
      have H' : ¬p∣N-k := fun e => H ((Nat.dvd_sub_iff_right le (dvd_mul_right p M)).mp e)
      have ke : ((N-k:ℕ):ModTwo p)= -(k:ModTwo p) := by rw [Nat.cast_sub le,scale,zero_sub]
      have hu := (ZMod.isUnit_iff_coprime k (p^2)).mpr (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr H).symm.pow_right 2)
      change L5 p s k*L5 p s (N-k)=_
      rw [L5,L5,if_neg H,if_neg H',ke,neg_inv hu,show N-k=_ from comp i (by omega)]
      dsimp only [k]; push_cast; ring
    have dv : (p:ℤ)∣(t:ℤ)+(u:ℤ)+1 := by
      have e : (t:ℤ)+(u:ℤ)+1=(M:ℤ) := by exact_mod_cast tu
      rw [e]; exact_mod_cast (dvd_mul_right p h)
    have blk := block_pair hp s (t:ℤ) (u:ℤ) dv
    simp only [Int.cast_natCast] at blk
    conv => lhs; arg 1; rw [←Nat.sub_add_cancel (Fact.out : p.Prime).pos]
    rw [sum_range_succ',sum_congr rfl one,sum_neg_distrib,blk]
    simp [V,L5,u]
  have eq : ∑ k ∈ range N,V k= -(baseKernel p s*(convZ M:ModTwo p)) := by
    rw [show N=p*M from rfl,AperyLucas.rectangles,sum_congr rfl (fun t ht => paired t (mem_range.mp ht)),
      sum_neg_distrib,convZ,Int.cast_sum,mul_sum]
    congr 1; apply sum_congr rfl; intro t _
    simp [B2,bilateral_nat]; ring
  apply AperyResidueTwo.from_zero
  simpa only [eq,neg_add_cancel] using AperyResidueTwo.add left right

#print axioms square_blocks
end AperyLogBlocks

