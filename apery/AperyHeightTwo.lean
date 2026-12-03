import AperyLiftAssembly
import AperyLiftTransfer

namespace AperyLiftProof
open PowerSeries AperyLiftLocal AperyLiftData AperyLiftCyclotomic AperyLiftDeformation AperyLiftTransfer
open AperyLiftSpecialization AperyLiftEvaluation AperyReflection
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1000000 in
theorem edge_digit (hp : 7≤p) (h g : localRat p) (h2 : Hloc p 2=2*p*h) (h4 : Hloc p 4=4*p*g) :
    let f := incl (ModTwo p)
    let w := root (ModTwo p)
    let v := w^2+w^3
    let m : AperyLiftCyclotomic.Ext (ModTwo p) := p;
    -(1-m)^2*(fourth w (p-2)-(-3+5*m)*fourth w (p-1)) =
    -((10*v-10-5*(-3+5*m))*(1+2*m))-25*(v+11)*m*scalar f h+100*m*scalar f (zloc p) := by
  intro f w v m
  let K := AperyLiftCyclotomic.Ext (ModTwo p)
  let ideal : Ideal K⟦X⟧ := Ideal.span {X^5}
  let π := Ideal.Quotient.mk ideal
  let c := π.comp (C (R:=K))
  let F := c.comp f
  have s5 : (π X)^5=0 := by
    rw [←map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have phi : AperyVariation.phi (c w)=0 := by
    simpa only [AperyVariation.phi,map_pow,map_add,map_one,map_zero] using congrArg c (phi_root (ModTwo p))
  have e := AperyLiftAssembly.evaluated F hp (π X) (c w) s5 phi h g h2 h4
  have transfer {i : ℕ} (hi : i<p) : π (deform (C w) X i) = deform (c w) (π X) i := by
    apply map_deform _ _ _ _ (regular_series w i _)
    intro j pos le
    simpa only [map_natCast] using (small_unit (p:=p) j pos (by omega)).map f
  let c₂ := 10-5*v
  let c₃ := -(15*v)-(20+10*v)*m
  let c₄ := -((10*v-10-5*(-3+5*m))*(1+2*m))-25*(v+11)*m*scalar f h+100*m*scalar f (zloc p)
  let bstar := -3+5*m
  let A : K⟦X⟧ := C (-(1-m)^2)*(deform (C w) X (p-2)-C bstar*deform (C w) X (p-1))
  let B : K⟦X⟧ := C c₂*X^2+C c₃*X^3+C c₄*X^4
  have eq : π A=π B := by
    simp only [A,B,map_add,map_mul,map_sub,map_pow,transfer (show p-2<p by omega),transfer (show p-1<p by omega)]
    change c (-(1-m)^2)*(deform (c w) (π X) (p-2)-c (-3+5*m)*deform (c w) (π X) (p-1))=
      c c₂*(π X)^2+c c₃*(π X)^3+c c₄*(π X)^4
    simp only [c₂,c₃,c₄,v,m,map_add,map_mul,map_sub,map_pow,map_neg,map_one,map_ofNat,map_natCast]
    dsimp only [digit,square] at e
    dsimp only [F,scalar,RingHom.comp_apply] at e ⊢
    linear_combination (norm := ring) e
  have vanish : X^5∣A-B := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    (show π (A-B)=0 by rw [map_sub,eq,sub_self]))
  have coeffEq := X_pow_dvd_iff.mp vanish 4 (by decide)
  change coeff 4 (A-B)=0 at coeffEq
  simp only [A,B,map_sub,map_add,coeff_C_mul,coeff_X_pow] at coeffEq
  norm_num at coeffEq
  exact sub_eq_zero.mp coeffEq

end AperyLiftProof

namespace AperyLogBlocks
open OeisA363986Part23 AperyBernoulli AperyLiftLocal AperyLiftCyclotomic AperyLiftData AperyLiftSpecialization AperyReflection
variable {p : ℕ} [Fact p.Prime]

theorem partialSum_dvd (hp : 7≤p) : pDvdRat p 2 (partialSum (p-1)) := by
  let _ : Fact (1<p^2) := ⟨by nlinarith⟩
  let f := incl (ModTwo p)
  let w := root (ModTwo p)
  let v := w^2+w^3
  let m : AperyLiftCyclotomic.Ext (ModTwo p) := p
  have ph := phi_root (ModTwo p)
  have hv : v^2+v-1=0 := by
    dsimp only [v,w,AperyVariation.phi] at *
    linear_combination (norm := ring) ((root (ModTwo p))^2+root (ModTwo p)-1)*ph
  obtain ⟨h,hh⟩ := scale_moment hp 2 (Or.inl rfl)
  obtain ⟨g,hg⟩ := scale_moment hp 4 (Or.inr rfl)
  norm_num at hh hg
  apply partialSum_of_boundary_digit hp f (incl_injective _) v hv (Tloc p) (Hloc p 2) (zloc p)
    Tval (Hval 2) (zval hp)
  have r := AperyLiftTransfer.residue_edge hp
  have e := AperyLiftProof.edge_digit hp h g hh hg
  have q := congrArg (scalar f) hh
  simp only [map_mul,map_ofNat,map_natCast] at q
  change scalar f (Hloc p 2)=2*m*scalar f h at q
  change 2*(5*v-5)*scalar f (Tloc p)= -25*(v+11)*scalar f (Hloc p 2)+200*m*scalar f (zloc p)
  change (5*v-5)*scalar f (Tloc p)= -(1-m)^2*(_-(-3+5*m)*_)+(10*v-10-5*(-3+5*m))*(1+2*m) at r
  change -(1-m)^2*(_-(-3+5*m)*_)= -((10*v-10-5*(-3+5*m))*(1+2*m))-25*(v+11)*m*scalar f h+
    100*m*scalar f (zloc p) at e
  linear_combination (norm := ring) 2*r+2*e+25*(v+11)*q

theorem liftedT_congruence (hp : 7≤p) :
    pDvdRat p 2 (3*liftedT p+5*(p:ℚ)*bernoulli (p-3)) := by
  have h := partialSum_dvd hp
  rw [test_split] at h
  have inv := pDvdRat_inv_nat (p:=p) (by decide : 0<2)
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  convert pDvdRat_mul inv (pDvdRat_sub (pDvdRat_mul (pDvdRat_of_int_zero p 3) h)
    (pDvdRat_mul (pDvdRat_of_int_zero p 5) (inverse_square_bernoulli hp))) using 1
  push_cast; ring

#print axioms partialSum_dvd
#print axioms liftedT_congruence
end AperyLogBlocks

namespace AperyDiagonal
theorem height_two_dvd {p : ℕ} [Fact p.Prime] (hp : 7≤p) (s : Bool) (n : ℕ) :
    (p:ℤ)^6 ∣ (u s (n*p^2)).num-(u s (n*p)).num :=
  AperyLogBlocks.height_two_test hp (AperyLogBlocks.partialSum_dvd hp) s n

#print axioms height_two_dvd
end AperyDiagonal
