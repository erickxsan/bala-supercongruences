import AperyTowerSeriesVector
import AperyTowerVectorMap
import AperyTowerEndpoint

namespace AperyTowerEndpoint
open AperyTowerHarmonic AperyLiftLocal AperyLiftCyclotomic AperyVariation PowerSeries
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime]

noncomputable def seriesPair {R : Type*} [CommRing R] (f : localRat p →+* R) (w : R) (a : ℕ) :=
  triangularVector (C.comp f) a (qa (C w) X) (qb (C w) X) (qd (C w) X) (qe (C w) X)

theorem seriesPair_map {R S : Type*} [CommRing R] [CommRing S] (f : localRat p →+* R)
    (h : R →+* S) (w : R) (a : ℕ) :
    (map h (seriesPair f w a).1,map h (seriesPair f w a).2)=seriesPair (h.comp f) (h w) a := by
  obtain ⟨_,hr,hp'⟩ := params_regular w
  have e := triangularVector_map (C.comp f) (map h) a (qa (C w) X) (qb (C w) X) (qd (C w) X)
    (qe (C w) X) (fun x => hr _) (fun x => hp' _)
  have hom : (map h).comp (C.comp f)=C.comp (h.comp f) := by ext x; simp
  simpa only [seriesPair,hom,qa,qb,qd,qe,map_mul,map_sub,map_pow,map_C,map_X] using e

noncomputable def edgeValue {R : Type*} [CommRing R] (w : R) (V : R⟦X⟧ × R⟦X⟧) : R :=
  let v := w^2+w^3
  let b := coeff 0 V.1
  let c := coeff 0 V.2
  show R from -(c*coeff 4 V.1-b*coeff 4 V.2)-(10-15*v)*c*b-(10*v-10)*c^2

theorem edgeValue_map {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S) (w : R)
    (V : R⟦X⟧ × R⟦X⟧) :
    h (edgeValue w V)=edgeValue (h w) (map h V.1,map h V.2) := by
  simp only [edgeValue,coeff_map,map_add,map_sub,map_neg,map_mul,map_ofNat,map_pow]

theorem edge_field {K : Type*} [Field K] [CharZero K] (hp : 7≤p) (w : K) (hw : phi w=0) (a : ℕ) :
    edgeValue w (seriesPair ((Rat.castHom K).comp (localRat p).subtype) w a)=
      (5*(w^2+w^3)-5)*((p^a:ℕ):K)^2*(AperyLogBlocks.liftedT (p^a):K) := by
  let n := p^a
  have odd : Odd n := ((Fact.out : p.Prime).odd_of_ne_two (by omega)).pow
  have zero (i : ℕ) : coeff 0 (rescale (n:K) (Y w i))=value K i := by
    have reg : AperyInterior.RegularTo K (i+1) := fun j pos _ => Nat.cast_ne_zero.mpr pos.ne'
    simpa only [coeff_rescale,pow_zero,one_mul] using
      (AperyInterior.initial_orders reg w hw (AperyInterior.equations_regular reg (by norm_num) w hw) i (by omega)).1
  have e := exact_rescaled w hw n odd
  change edgeValue w (triangularVector (fieldSeriesMap p K) a _ _ _ _)=_
  rw [series_vector_eq hp w a]
  dsimp only [edgeValue]
  dsimp only [n] at zero
  simp only [zero]
  simpa only [map_sub,coeff_C_mul] using e.symm

#print axioms edge_field
end AperyTowerEndpoint
