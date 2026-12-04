import AperyTowerFarInput
import AperyTowerScalar

namespace AperyTowerEndpoint
open Finset AperyTowerPair AperyTowerMatrix AperyReflection AperyDiagonal AperyLogBlocks
open AperyBernoulli OeisA363986Part23
variable {p : ℕ} [Fact p.Prime]

/-- A distant positive complementary block recovers the bilateral endpoint
at prescribed precision, including its sign and the common right factor. -/
theorem far_block (hp : 7≤p) (a K E : ℕ) (hk : 0 < K) (prec : E≤K)
    (large : ∀ j < p^a,E+padicValNat p (j.factorial^2)≤a+K) :
    let P := p^a
    let N := p^(a+K)
    pDvdRat p E ((P:ℚ)^2*blockSum true P 0 (p^K-1)+
      (BN (N-1):ℚ)*(P:ℚ)^2*(liftedT P/25)) := by
  intro P N
  let C := (BN (N-1):ℚ)
  have pos : 0 < P := pow_pos (Fact.out : p.Prime).pos _
  have top : P≤N := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
  have Nprod : N=P*p^K := pow_add .. 
  have b : P*(p^K-1)+P=N := by
    rw [←Nat.mul_succ,Nprod]
    congr 1
    have := pow_pos (Fact.out : p.Prime).pos K
    omega
  rw [liftedT_pairs,show ∀ y : ℚ,25*y/25=y by intro y; ring,blockSum,mul_sum,mul_sum,←sum_add_distrib]
  apply pDvdRat_sum
  intro i hi
  have il := mem_range.mp hi
  by_cases iz : i=0
  · simp [iz,pDvdRat_zero]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero iz
  let i := j+1
  let l := N-i
  have ip : 0 < i := Nat.succ_pos _
  have lp : 0 < l := by dsimp only [l,i]; omega
  have il' : i < P := il
  have li : i+l=N := by dsimp only [l]; omega
  have eqL : P*(p^K-1)+(P-i)=l := by dsimp only [l]; omega
  simp only [Nat.succ_ne_zero,if_false,Nat.mul_zero,Nat.zero_add]
  change pDvdRat p E ((P:ℚ)^2*kernel true i (P*(p^K-1)+(P-i))+
    C*(P:ℚ)^2*(pairWeight i*((i:ℚ)⁻¹)^2))
  rw [eqL]
  let A := (input true i:ℚ)
  let B := (-1:ℚ)^i*(input false i:ℚ)
  have ref := reflected_positive hp E j (a+K) (by omega) (large j (by omega)) (large i il')
  dsimp only at ref
  have dr := pDvdRat_of_int _ ref
  push_cast at dr
  change pDvdRat p E ((input true l:ℚ)-B*C) at dr
  have eqv := complementary_val (p:=p) (a:=a) (M:=N) (by rw [Nprod]; exact dvd_mul_right ..)
    li ip.ne' lp.ne' (Nat.not_dvd_of_pos_of_lt ip il')
  let v := padicValNat p i
  have v₀ : v≤a := eqv.2.le
  have I : pDvdRat p 0 ((P:ℚ)/i) := by
    have h := pDvdRat_div_nat (Fact.out : p.Prime) ip (le_refl v) v₀ (prime_power (p:=p) a)
    simpa only [P,Nat.cast_pow] using pDvdRat_mono (Nat.zero_le _) h
  have L : pDvdRat p 0 ((P:ℚ)/l) := by
    have h := pDvdRat_div_nat (Fact.out : p.Prime) lp eqv.1.le v₀ (prime_power (p:=p) a)
    simpa only [P,Nat.cast_pow] using pDvdRat_mono (Nat.zero_le _) h
  have S : pDvdRat p E ((N:ℚ)/l) := by
    have h := pDvdRat_div_nat (Fact.out : p.Prime) lp eqv.1.le (by omega : v≤a+K)
      (prime_power (p:=p) (a+K))
    simpa only [N,Nat.cast_pow] using pDvdRat_mono (by omega : E≤a+K-v) h
  have a0 : pDvdRat p 0 A := pDvdRat_of_int_zero p (input true i:ℤ)
  have b0 : pDvdRat p 0 B := by
    simpa only [B,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast] using
      pDvdRat_of_int_zero p ((-1:ℤ)^i*input false i)
  have c0 : pDvdRat p 0 C := pDvdRat_of_int_zero p (BN (N-1):ℤ)
  have first := pDvdRat_mul (pDvdRat_mul (pDvdRat_mul I L) a0) dr
  have second := pDvdRat_mul (pDvdRat_mul (pDvdRat_mul (pDvdRat_mul (pDvdRat_mul I I) a0) b0) c0) S
  simp only [Nat.zero_add,Nat.add_zero] at first second
  convert pDvdRat_add first second using 1
  simp only [kernel,c,if_neg ip.ne',if_neg lp.ne',pairWeight,A,B]
  have ni : (i:ℚ)≠0 := by exact_mod_cast ip.ne'
  have nl : (l:ℚ)≠0 := by exact_mod_cast lp.ne'
  have cast : (N:ℚ)=(i:ℚ)+l := by exact_mod_cast li.symm
  rw [cast]
  field_simp [ni,nl]
  ring

#print axioms far_block
end AperyTowerEndpoint

