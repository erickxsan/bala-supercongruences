import AperyTowerFarBlock

namespace AperyTowerEndpoint
open Finset Matrix AperyTowerPair AperyTowerMatrix AperyReflection AperyDiagonal AperyLogBlocks
open AperyBernoulli AperyTowerTriangular OeisA363986Part23
variable {p : ℕ} [Fact p.Prime]

def endpointMass (p a : ℕ) := (p:ℚ)^(2*a)*(liftedT (p^a)/25)

theorem endpointMass_integral (a : ℕ) : pDvdRat p 0 (endpointMass p a) := by
  let P := p^a
  have pow : (p:ℚ)^(2*a)=(P:ℚ)^2 := by simp only [P,Nat.cast_pow,←pow_mul,Nat.mul_comm]
  rw [endpointMass,pow,liftedT_pairs,show ∀ x : ℚ,25*x/25=x by intro x; ring,mul_sum]
  apply pDvdRat_sum
  intro i hi
  by_cases z : i=0
  · simp [z,pDvdRat_zero]
  have div := pDvdRat_mono (by decide : 0≤1) (proper_argument (Nat.pos_of_ne_zero z) (mem_range.mp hi))
  have B := pDvdRat_of_int_zero p ((-1:ℤ)^i*input true i*input false i)
  convert pDvdRat_mul B (pDvdRat_pow div 2) using 1
  simp only [P,pairWeight,Nat.cast_pow,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,div_eq_mul_inv]
  ring

private theorem edge_gain (hp : 7≤p) (k : ℕ) :
    pDvdRat p (3*(k+1)) ((BN (p^(k+1)-1):ℚ)-BN (p^k-1)) := by
  simpa [orbit,(Fact.out : p.Prime).ne_zero,show p^(k+1)≠0 from pow_ne_zero _ (Fact.out : p.Prime).ne_zero,
    show p^k≠0 from pow_ne_zero _ (Fact.out : p.Prime).ne_zero] using orbit_gain hp k 1 1

private theorem edge_residue (hp : 7≤p) (k : ℕ) :
    pDvdRat p 1 ((BN (p^k-1):ℚ)-1) := by
  induction k with
  | zero => simp [BN,pDvdRat_zero]
  | succ k ih =>
    simpa only [sub_add_sub_cancel] using pDvdRat_add (pDvdRat_mono (by omega : 1≤3*(k+1)) (edge_gain hp k)) ih

/-- Compare the penultimate block digit directly with the bilateral endpoint
by reflecting a distant positive block. This uses symmetric denominators. -/
theorem origin_of_bilateral (hp : 7≤p) (a : ℕ) (weak : TreeBound true p a (3*a+2) 1)
    (mass : pDvdRat p (3*(a+1)) (endpointMass p (a+1)-endpointMass p a)) :
    pDvdRat p (3*(a+1)) (treeDiff true p a 0 0 0 0) := by
  let E := 3*(a+1)
  let P := p^(a+1)
  let K := E+1+∑ j ∈ range P,padicValNat p (j.factorial^2)
  have hk : 0<K := by dsimp only [K]; omega
  have ek : E≤K := by dsimp only [K]; omega
  have size (j : ℕ) (lt : j<P) : E+padicValNat p (j.factorial^2)≤K := by
    have le := single_le_sum (f:=fun j => padicValNat p (j.factorial^2)) (fun _ _ => Nat.zero_le _) (mem_range.mpr lt)
    dsimp only [K]; omega
  have low := far_block hp a K E hk ek
    (fun j hj => by have := size j (lt_of_lt_of_le hj (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_succ a))); omega)
  have high := far_block hp (a+1) K E hk ek (fun j hj => by have := size j hj; omega)
  let C := (BN (p^(a+K)-1):ℚ)
  let H := (BN (p^(a+1+K)-1):ℚ)
  let b := p^K-1
  let u := treeDiff true p a 0 0 0 0
  let F := fun k => (p:ℚ)^(2*k)*blockSum true (p^k) 0 b
  have block (k : ℕ) (A : ℚ) : ((p^k:ℕ):ℚ)^2*blockSum true (p^k) 0 b+
      A*((p^k:ℕ):ℚ)^2*(liftedT (p^k)/25)=F k+A*endpointMass p k := by
    simp only [F,endpointMass,Nat.cast_pow,←pow_mul,Nat.mul_comm,mul_assoc]
  change pDvdRat p E (((p^a:ℕ):ℚ)^2*blockSum true (p^a) 0 b+C*((p^a:ℕ):ℚ)^2*(liftedT (p^a)/25)) at low
  change pDvdRat p E (((p^(a+1):ℕ):ℚ)^2*blockSum true (p^(a+1)) 0 b+H*((p^(a+1):ℕ):ℚ)^2*(liftedT (p^(a+1))/25)) at high
  rw [block a] at low
  rw [block (a+1)] at high
  change pDvdRat p E (F a+C*endpointMass p a) at low
  change pDvdRat p E (F (a+1)+H*endpointMass p (a+1)) at high
  have delta : pDvdRat p E (H-C) := by
    dsimp only [H,C]; rw [show a+1+K=a+K+1 by omega]
    exact pDvdRat_mono (by dsimp [E]; omega) (edge_gain hp (a+K))
  have hz : pDvdRat p 0 H := pDvdRat_of_int_zero p (BN (p^(a+1+K)-1):ℤ)
  have differ : pDvdRat p E (F (a+1)-F a) := by
    have x := pDvdRat_mul hz mass
    have y := pDvdRat_mul delta (endpointMass_integral (p:=p) a)
    simp only [Nat.add_zero,Nat.zero_add] at x y
    convert pDvdRat_sub (pDvdRat_sub high low) (pDvdRat_add x y) using 1
    ring
  have sc := block_scalar hp true a weak 0 b
  have eqn : (p:ℚ)^(2*a)*relativeBlock true p a 0 b=F (a+1)-F a := by
    simp only [F,relativeBlock,show 2*(a+1)=2*a+2 by omega,pow_add]; ring
  rw [eqn,show BN 0=1 by simp [BN],Nat.cast_one,mul_one] at sc
  have elim := pDvdRat_sub differ sc
  rw [sub_sub_cancel] at elim
  have v : pDvdRat p (3*a+2) u := (weak 0 0 0 0 0 (by simp) (by simp) 0 0).1
  have err := pDvdRat_mul v (edge_residue hp K)
  change pDvdRat p E (u*(BN b:ℚ)) at elim
  change pDvdRat p (3*a+2+1) (u*((BN b:ℚ)-1)) at err
  rw [show 3*a+2+1=E by dsimp [E]; omega] at err
  convert pDvdRat_sub elim err using 1
  change u=_
  ring

#print axioms origin_of_bilateral
end AperyTowerEndpoint

