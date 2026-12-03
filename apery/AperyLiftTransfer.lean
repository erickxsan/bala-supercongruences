import AperyLiftDeformation

namespace AperyLiftTransfer
open AperyLiftLocal AperyLiftData AperyLiftCyclotomic AperyLiftDeformation AperyVariation AperyReflection PowerSeries
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime]

noncomputable def fourth {R : Type*} [CommRing R] (w : R) (n : ℕ) : R :=
  coeff 4 (deform (C w) (X:R⟦X⟧) n)

theorem fourth_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (w : R) (n : ℕ)
    (reg : ∀ j, 0<j → j≤n → IsUnit (j:R)) :
    f (fourth w n)=fourth (f w) n := by
  dsimp only [fourth]
  rw [←coeff_map,map_deform _ _ _ _ (regular_series _ n reg),map_C,map_X]

private theorem local_unit {n : ℕ} (hn : n<p) (j : ℕ) (hj : 0<j) (h : j≤n) :
    IsUnit (j:AperyLiftCyclotomic.Ext (localRat p)) := by
  have a := inv_unit (p:=p) (i:=j-1) (by omega)
  rw [←Nat.cast_add_one,show j-1+1=j by omega] at a
  have u : IsUnit (j:localRat p) := isUnit_iff_exists_inv.mpr ⟨_,a⟩
  simpa only [map_natCast] using u.map (incl (localRat p))

set_option maxHeartbeats 1000000 in
/-- Denominator-cleared Wronskian after specializing the cyclotomic coefficients
in characteristic p². Both fourth coefficients are taken on the actual
terminating deformations over the residue algebra. -/
theorem residue_edge (hp : 7≤p) :
    let K := AperyLiftCyclotomic.Ext (ModTwo p)
    let w := root (ModTwo p)
    let v := w^2+w^3
    let m : K := p
    let Z₁ := fourth w (p-1)
    let Z₂ := fourth w (p-2)
    (5*v-5)*incl (ModTwo p) (reduce (Tloc p)) =
    -(1-m)^2*(Z₂-(-3+5*m)*Z₁)+(10*v-10-5*(-3+5*m))*(1+2*m) := by
  intro K w v m Z₁ Z₂
  let A := AperyLiftCyclotomic.Ext (localRat p)
  let W := root (localRat p)
  let B (i : ℕ) : A := BN i
  let Z' := fourth W
  let u := (localRat p).subtype
  let L := transport u
  let V := W^2+W^3
  let q : A := (p:A)-1
  have cast_reg {i : ℕ} (hi : i<p) := fourth_map L W i (local_unit hi)
  have e : q^2*((5*V-5)*incl (localRat p) (Tloc p)) =
      q^4*(B (p-2)*Z' (p-1)-B (p-1)*Z' (p-2)) +
      ((10*V-10)*B (p-1)^2-5*B (p-1)*B (p-2)) := by
    apply transport_injective u Subtype.val_injective
    change L _=L _
    have f (i : ℕ) (hi : i<p) : L (Z' i)=Z (root ℚ) i := by
      rw [show L (Z' i)=fourth (L W) i from cast_reg hi]
      rw [show L W=root ℚ from transport_root u,fourth,field_value]; rfl
    have qeq : L q=(p:AperyLiftCyclotomic.Ext ℚ)-1 := by simp [L,q]
    have veq : L V=(root ℚ)^2+(root ℚ)^3 := by simp [V,L,W]
    have teq : L (incl (localRat p) (Tloc p))=(AperyLogBlocks.liftedT p:AperyLiftCyclotomic.Ext ℚ) := by
      rw [show L (incl (localRat p) (Tloc p))=incl ℚ (u (Tloc p)) from transport_incl ..]
      change incl ℚ (Tloc p:ℚ)=_
      rw [Tval]; exact map_ratCast _ _
    have bz (i : ℕ) : L (B i)=value (AperyLiftCyclotomic.Ext ℚ) i := map_natCast _ _
    simp only [map_mul,map_add,map_sub,map_ofNat,map_pow,qeq,veq,teq,bz,f _ (show p-2<p by omega),
      f _ (show p-1<p by omega)]
    have he := AperyLiftEdge.exact_edge hp (root ℚ) (phi_root ℚ)
    have h0 : (p:AperyLiftCyclotomic.Ext ℚ)-1≠0 := by
      rw [sub_ne_zero]; exact_mod_cast (show p≠1 by omega)
    field_simp [h0] at he
    linear_combination (norm := ring) he
  let r := transport (reduce (p:=p))
  have er := congrArg r e
  have zz {i : ℕ} (hi : i<p) : r (Z' i)=fourth w i := by
    rw [show r (Z' i)=fourth (r W) i from fourth_map _ _ _ (local_unit hi)]
    rw [show r W=w from transport_root ..]
  have rv : r V=v := by simp [v,V,r,W,w]
  have rq : r q=m-1 := by simp [q,m]
  have ord := AperyLiftEdge.ordinary_edge hp
  have rb (i : ℕ) : r (B i)=incl (ModTwo p) (BN i:ModTwo p) := by simp [B]
  have t : r (incl (localRat p) (Tloc p))=incl (ModTwo p) (reduce (Tloc p)) := transport_incl ..
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,rq,rv,t,rb,ord.1,ord.2,
    map_neg,map_one,map_natCast,zz (show p-1<p by omega),zz (show p-2<p by omega)] at er
  have m2 : m^2=0 := by
    have h : (p:ModTwo p)^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
    simpa only [map_pow,map_natCast,map_zero,m] using congrArg (incl (ModTwo p)) h
  change (m-1)^2*((5*v-5)*incl (ModTwo p) (reduce (Tloc p))) =
    (m-1)^4*((-3+5*m)*Z₁-1*Z₂)+((10*v-10)*1^2-5*1*(-3+5*m)) at er
  linear_combination (norm := ring_nf) (1+2*m)*er +
    (3-2*m)*((5*v-5)*incl (ModTwo p) (reduce (Tloc p)))*m2 +
    (2*m^3-7*m^2+8*m-3)*((-3+5*m)*Z₁-Z₂)*m2

#print axioms residue_edge
end AperyLiftTransfer
