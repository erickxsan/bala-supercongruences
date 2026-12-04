import AperyTowerSeriesEdge
import AperyTowerLocalMass
import AperyTowerWronskianReduction

namespace AperyTowerEndpoint
open AperyTowerHarmonic AperyLiftLocal AperyLiftCyclotomic PowerSeries
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime]

/-- R15 with all entries in the local cyclotomic algebra. -/
theorem integral_edge (hp : 7≤p) (a : ℕ) :
    let f := incl (localRat p)
    let w := root (localRat p)
    edgeValue w (seriesPair f w a)=(5*(w^2+w^3)-5)*f (localMass p a) := by
  intro f w
  let u := (localRat p).subtype
  let L := transport u
  apply transport_injective u Subtype.val_injective
  change L _=L _
  rw [edgeValue_map,seriesPair_map]
  have hom : L.comp f=(Rat.castHom (Ext ℚ)).comp u := by
    ext x
    change L (incl (localRat p) x)=_
    rw [transport_incl]
    exact map_ratCast _ _
  have val : L (f (localMass p a))=((p^a:ℕ):Ext ℚ)^2*(AperyLogBlocks.liftedT (p^a):Ext ℚ) := by
    rw [show L (f (localMass p a))=incl ℚ (localMass p a:ℚ) from transport_incl ..,localMass_val]
    simp only [map_mul,map_pow,map_natCast]
    rw [show incl ℚ (AperyLogBlocks.liftedT (p^a))=_ from map_ratCast (incl ℚ) (AperyLogBlocks.liftedT (p^a))]
  have rootEq : L w=root ℚ := transport_root ..
  rw [hom,rootEq,edge_field hp _ (phi_root ℚ)]
  simp only [map_mul,map_sub,map_add,map_pow,map_ofNat,rootEq,val,mul_assoc]

theorem bilateral_cubic (hp : 7≤p) (a : ℕ) :
    OeisA363986Part23.pDvdRat p (3*(a+1)) (endpointMass p (a+1)-endpointMass p a) := by
  let k := 3*(a+1)
  let I : Ideal (localRat p) := Ideal.span {(p:localRat p)^k}
  let S := (localRat p) ⧸ I
  let red : localRat p →+* S := Ideal.Quotient.mk I
  let h := transport red
  let f := incl (localRat p)
  let w := root (localRat p)
  let g := h.comp f
  let W := h w
  have kill : (p:S)^k=0 := by
    rw [←map_natCast red,←map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have K : (p:(Ext S)⟦X⟧)^k=0 := by
    let z : S →+* (Ext S)⟦X⟧ := C.comp (incl S)
    rw [←map_natCast z,←map_pow,kill,map_zero]
  obtain ⟨ur,raw,pre⟩ := params_regular W
  have diff := triangularVector_cubic (C.comp g) hp a _ _ _ _ ur (fun x => raw _) (fun x => pre _)
  change (p:(Ext S)⟦X⟧)^k∣(seriesPair g W (a+1)).1-(seriesPair g W a).1 ∧
    (p:(Ext S)⟦X⟧)^k∣(seriesPair g W (a+1)).2-(seriesPair g W a).2 at diff
  rw [K,zero_dvd_iff,zero_dvd_iff,sub_eq_zero,sub_eq_zero] at diff
  have e (b : ℕ) : edgeValue W (seriesPair g W b)=
      (5*(W^2+W^3)-5)*incl S (red (localMass p b)) := by
    have z := congrArg h (integral_edge hp b)
    simpa only [edgeValue_map,seriesPair_map,map_mul,map_sub,map_add,map_ofNat,map_pow,
      transport_incl,h,W,g,w,f] using z
  have eqn := (e (a+1)).symm.trans ((congrArg (edgeValue W) (Prod.ext diff.1 diff.2)).trans (e a))
  let v := W^2+W^3
  have ph : AperyVariation.phi W=0 := by rw [show W=root S from transport_root ..]; exact phi_root S
  have hv : v^2+v-1=0 := by
    dsimp only [v,AperyVariation.phi] at *
    linear_combination (norm := ring) (W^2+W-1)*ph
  have vu : IsUnit (v-1) := isUnit_iff_exists_inv.mpr ⟨-2-v,by linear_combination -hv⟩
  have five : IsUnit (5:localRat p) := by
    have z := AperyLiftData.inv_unit (p:=p) (i:=4) (by omega)
    exact isUnit_iff_exists_inv.mpr ⟨AperyLiftData.invLocal p 4,by norm_num at z; exact z⟩
  have unit : IsUnit (5*v-5) := by
    rw [show 5*v-5=5*(v-1) by ring]
    exact (show IsUnit (5:Ext S) by simpa only [map_ofNat] using five.map ((incl S).comp red)).mul vu
  apply bilateral_of_local hp
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change red (_-_) = 0
  rw [map_sub,sub_eq_zero]
  cases subsingleton_or_nontrivial S with
  | inl hs => exact Subsingleton.elim _ _
  | inr hn => exact incl_injective S (unit.mul_left_cancel eqn)

#print axioms bilateral_cubic
end AperyTowerEndpoint

namespace AperyDiagonal

theorem tower_dvd {p : ℕ} [Fact p.Prime] (hp : 7≤p) (s : Bool) (n r : ℕ) (hr : 1≤r) :
    (p:ℤ)^(3*r)∣(u s (n*p^r)).num-(u s (n*p^(r-1))).num :=
  tower_dvd_of_bilateral hp (AperyTowerEndpoint.bilateral_cubic hp) s n r hr

#print axioms tower_dvd
end AperyDiagonal
