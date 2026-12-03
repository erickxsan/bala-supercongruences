import AperyInteriorCoeff
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
namespace AperyInterior
open PowerSeries
open scoped PowerSeries
variable {F : Type*} [Field F]

abbrev jetIdeal (F : Type*) [Field F] : Ideal F⟦X⟧ := Ideal.span {X^5}
abbrev π (F : Type*) [Field F] := Ideal.Quotient.mk (jetIdeal F)

theorem fifth_zero : ((π F) X)^5=0 := by
  rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (Set.mem_singleton _)

theorem extract (S T U : F⟦X⟧) (a b c q h j k M L : F) (hu : h≠0)
    (z : let f := π F
         let g := f.comp (C (R:=F))
         g (q*h)*(g a*f S-g b*f T-g c*f U)+
          (g j*(f X)^3+g (h*M)*(f X)^4)*f T+
          (g k*(f X)^3+g (h*L)*(f X)^4)*f U=0)
    (i : ℕ) (hi : i<5) :
    q*(a*coeff i S-b*coeff i T-c*coeff i U)+
      (j/h)*shift 3 i T+M*shift 4 i T+
      (k/h)*shift 3 i U+L*shift 4 i U=0 := by
  let V := C (q*h)*(C a*S-C b*T-C c*U)+
    ((C j*X^3+C (h*M)*X^4)*T)+((C k*X^3+C (h*L)*X^4)*U)
  have hV : π F V=0 := by
    simpa only [V,map_mul,map_add,map_sub,map_pow,RingHom.comp_apply] using z
  have hz := (X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hV))) i hi
  change coeff i V=0 at hz
  have sh (k : ℕ) (y : F⟦X⟧) (u : F) : coeff i ((C u * X^k)*y)=u*shift k i y := by
    rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul']; rfl
  dsimp only [V] at hz
  simp only [add_mul,(coeff (R:=F) i).map_add,(coeff (R:=F) i).map_sub,coeff_C_mul,sh] at hz
  field_simp [hu]
  linear_combination (norm := ring) hz

#print axioms extract
end AperyInterior
