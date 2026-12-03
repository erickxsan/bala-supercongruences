import AperyEndpointTerms

namespace AperyEndpoint
open AperyVariation PowerSeries
open scoped PowerSeries

variable {F R : Type*} [Field F] [CommRing R]
variable (f : F⟦X⟧ →+* R) {p : ℕ} [Fact p.Prime] [hchar : CharP F p]

include f hchar in
theorem p_cast : (p : R) = 0 := by
  have h := congrArg (f.comp (C (R:=F))) (CharP.cast_eq_zero F p)
  simpa only [map_natCast,map_zero] using h

include f hchar in
private theorem signed_choose (n k : ℕ) (v : ℤ)
    (h : (-1 : ZMod p)^k * (n.choose k : ZMod p) = (v : ZMod p)) :
    (-1 : R)^k * (n.choose k : R) = (v : R) := by
  let g := (f.comp (C (R:=F))).comp (ZMod.castHom (dvd_refl p) F)
  simpa only [map_mul,map_pow,map_neg,map_one,map_intCast,map_natCast] using congrArg g h

theorem den_block (hp : 7 ≤ p) (hs : (f X)^5=0) (a b : F⟦X⟧)
    (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) :
    den (f a) (f b) (p-1) = 1 ∧ den (f a) (f b) (p-2)*E (f a) (f b) = 1 := by
  have h : den (f a) (f b) (p-1) = 1 := by
    rw [den,block_product f hp a ha hs,block_product f hp b hb hs]
    ring
  refine ⟨h,?_⟩
  have idx : ((p-2 : ℕ) : R) = -2 := by
    rw [Nat.cast_sub (by omega),p_cast f (p:=p)]
    norm_num
  rw [show p-1=p-2+1 by omega,den_succ,idx] at h
  dsimp [E]
  linear_combination h

theorem mapped_Y (w : F) (n : ℕ) :
    let a := qa (C w) X
    let b := qb (C w) X
    let d := qd (C w) X
    let e := qe (C w) X
    f (Y w n) = (-1 : R)^n * den (f a) (f b) n * invD f (a-d) (b-e) n *
      ∑ k ∈ Finset.range (n+1), (-1 : R)^k * (n.choose k : R) *
      (rising ((n : R)+1+f a) k * rising ((n : R)+1+f b) k) * invD f d e k := by
  dsimp only
  simp only [Y,den,invD,← add_sub_assoc,map_mul,map_pow,map_neg,map_one,map_sum,rising_map,map_add,map_natCast]

theorem endpoint_values (hp : 7 ≤ p) (hs : (f X)^5=0) (w : F) :
    let a := qa (C w) X
    let b := qb (C w) X
    let d := qd (C w) X
    let e := qe (C w) X
    let I := invD f d e
    let h := hterm (f a) (f b) I
    let t := tterm (f a) (f b) I
    f (Y w (p-1)) = ∑ k ∈ Finset.range p, h k ∧
    E (f a) (f b) * f (Y w (p-2)) = -K (f a) (f b) (f d) (f e) -
      E (f a) (f b)*K (f a) (f b) (f d) (f e) * ∑ k ∈ Finset.range (p-1), (k+2 : R)*t k := by
  intro a b d e I h t
  have ha : a.constantCoeff = 0 := by simp [a,qa]
  have hb : b.constantCoeff = 0 := by simp [b,qb]
  have hd : d.constantCoeff = 0 := by simp [d,qd,qb]
  have he : e.constantCoeff = 0 := by simp [e,qe,qa]
  have had : (a-d).constantCoeff = 0 := by simp [ha,hd]
  have hbe : (b-e).constantCoeff = 0 := by simp [hb,he]
  have db := den_block f hp hs a b ha hb
  have db' := den_block f hp hs (a-d) (b-e) had hbe
  have j₁ := den_invD f (a-d) (b-e) had hbe (show p-1<p by omega)
  have j₂ := den_invD f (a-d) (b-e) had hbe (show p-2<p by omega)
  rw [db'.1,one_mul] at j₁
  have ji : invD f (a-d) (b-e) (p-2) = K (f a) (f b) (f d) (f e) := by
    have q := db'.2
    change _ * E _ _ = 1 at q
    have eqn : E (f (a-d)) (f (b-e)) = K (f a) (f b) (f d) (f e) := by simp [E,K]
    rw [eqn] at q
    linear_combination (norm := ring) K (f a) (f b) (f d) (f e)*j₂ - invD f (a-d) (b-e) (p-2)*q
  have cast₁ : ((p-1 : ℕ) : R) = -1 := by
    rw [Nat.cast_sub (by omega),p_cast f (p:=p)]; norm_num
  have cast₂ : ((p-2 : ℕ) : R) = -2 := by
    rw [Nat.cast_sub (by omega),p_cast f (p:=p)]; norm_num
  obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have even₁ : Even (p-1) := ⟨k,by omega⟩
  have odd₂ : Odd (p-2) := ⟨k-1,by omega⟩
  have izero : I 0 = 1 := by simp [I,invD,den,rising]
  constructor
  · have hy := mapped_Y f w (p-1)
    change f (Y w (p-1)) = (-1 : R)^(p-1)*den (f a) (f b) (p-1)*invD f (a-d) (b-e) (p-1)*_ at hy
    rw [even₁.neg_one_pow,db.1,j₁,one_mul,one_mul,one_mul] at hy
    rw [hy,show p-1+1=p by omega,cast₁,neg_add_cancel,zero_add,zero_add]
    apply Finset.sum_congr rfl
    intro j hj
    have hch := signed_choose f (p:=p) (p-1) j 1 (by simpa using AperyResidues.last_choose j (Finset.mem_range.mp hj))
    simp only [Int.cast_one] at hch
    rw [hch,one_mul]
    rfl
  · let z (j : ℕ) := (j+1 : R) *
      (rising (f a-1) j * rising (f b-1) j) * I j
    have hy := mapped_Y f w (p-2)
    change f (Y w (p-2)) = (-1 : R)^(p-2)*den (f a) (f b) (p-2)*invD f (a-d) (b-e) (p-2)*_ at hy
    rw [odd₂.neg_one_pow,ji,cast₂,show (-2 : R)+1 = -1 by ring] at hy
    have hsum : f (Y w (p-2)) =
      -den (f a) (f b) (p-2)*K (f a) (f b) (f d) (f e) * ∑ j ∈ Finset.range (p-1), z j := by
      rw [hy,neg_one_mul,show p-2+1=p-1 by omega]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hc := signed_choose f (p:=p) (p-2) j ((j : ℤ)+1) (by
        simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one] using
          AperyResidues.penultimate_choose (p:=p) (by omega) j (by have := Finset.mem_range.mp hj; omega))
      simp only [Int.cast_add,Int.cast_natCast,Int.cast_one] at hc
      rw [hc]
      dsimp only [z,I,a,b]
      simp only [sub_eq_neg_add,d,e]
    have zero₁ : z (p-1) = 0 := by simp [z,cast₁]
    have ext : ∑ j ∈ Finset.range (p-1), z j = ∑ j ∈ Finset.range (p-1+1), z j := by
      rw [Finset.sum_range_succ,zero₁,add_zero]
    have zh : z 0 = 1 := by simp [z,rising,izero]
    have zs (j : ℕ) : z (j+1) = E (f a) (f b)*((j+2 : R)*t j) := by
      simp only [z,t,tterm,rising_head,Nat.cast_add,Nat.cast_one]
      rw [show 1+(f a-1)=f a by ring,show 1+(f b-1)=f b by ring]
      dsimp only [E]
      ring
    rw [ext,Finset.sum_range_succ',zh] at hsum
    simp_rw [zs] at hsum
    rw [← Finset.mul_sum] at hsum
    rw [hsum]
    linear_combination (norm := ring)
      -(K (f a) (f b) (f d) (f e)*(E (f a) (f b)*(∑ k ∈ Finset.range (p-1), (k+2 : R)*t k)+1))*db.2

#print axioms endpoint_values
end AperyEndpoint
