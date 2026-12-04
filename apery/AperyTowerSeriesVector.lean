import AperyTowerTerminatingPrefactor

namespace AperyTowerHarmonic
open Finset PowerSeries AperyLiftLocal AperyVariation AperyContiguous AperyEndpoint AperyLiftDeformation AperyLiftTelescoping
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime]

noncomputable def fieldSeriesMap (p : ℕ) (K : Type*) [Field K] [CharZero K] : localRat p →+* K⟦X⟧ :=
  PowerSeries.C.comp ((Rat.castHom K).comp (localRat p).subtype)

theorem params_regular {R : Type*} [CommRing R] (w : R) :
    let A := qa (C w) (X:R⟦X⟧)
    let B := qb (C w) X
    let D := qd (C w) X
    let E := qe (C w) X
    IsUnit (ratioLinear A B D E) ∧
      (∀ x : R⟦X⟧,IsUnit (triangularDen D E x)) ∧
      (∀ x : R⟦X⟧,IsUnit (triangularDen (A-D) (B-E) x)) := by
  intro A B D E
  constructor
  · rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [ratioLinear,A,B,D,E,qa,qb,qd,qe]
  constructor <;> intro x <;> rw [PowerSeries.isUnit_iff_constantCoeff] <;>
    simp [triangularDen,A,B,D,E,qa,qb,qd,qe]

private theorem series_den_unit {K : Type*} [Field K] [CharZero K] (d e : K⟦X⟧)
    (hd : constantCoeff d=0) (he : constantCoeff e=0) (k : ℕ) : IsUnit (den d e k) := by
  have h (z : K⟦X⟧) (hz : constantCoeff z=0) (n : ℕ) :
      constantCoeff (rising (1+z) n)=(n.factorial:K) := by
    induction n with
    | zero => simp [rising]
    | succ n ih =>
      rw [rising_succ,map_mul,ih,Nat.factorial_succ,Nat.cast_mul]
      simp [hz]; ring
  rw [PowerSeries.isUnit_iff_constantCoeff,den,map_mul,h d hd,h e he]
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero) (Nat.cast_ne_zero.mpr k.factorial_ne_zero)).isUnit

/-- The two integral triangular expressions map to the original rescaled
power series in characteristic zero, including n=1. -/
theorem series_vector_eq {K : Type*} [Field K] [CharZero K] (hp : 7≤p) (w : K) (a : ℕ) :
    let n := p^a
    let A := qa (C w) (X:K⟦X⟧)
    let B := qb (C w) X
    let D := qd (C w) X
    let E := qe (C w) X
    triangularVector (fieldSeriesMap p K) a A B D E =
      (rescale (n:K) (Y w n),rescale (n:K) (Y w (n-1))) := by
  intro N A B D E
  let f := fieldSeriesMap p K
  let m := (N:K⟦X⟧)
  let n := N-1
  have hn : n+1=N := Nat.sub_add_cancel (pow_pos (Fact.out : p.Prime).pos a)
  have prop := (Fact.out : p.Prime).odd_of_ne_two (by omega : p≠2)
  have odd : Odd (n+1) := hn ▸ prop.pow
  let J := fun j : ℕ => (C (((j:K)+1)⁻¹):K⟦X⟧)
  have inv (j : ℕ) : (j+1:K⟦X⟧)*J j=1 := by
    rw [show (j+1:K⟦X⟧)=C ((j:K)+1) by simp,show J j=C ((j:K)+1)⁻¹ from rfl,←map_mul,mul_inv_cancel₀ (Nat.cast_add_one_ne_zero j),map_one]
  obtain ⟨_,raw,pre⟩ := params_regular w
  have denH (k : ℕ) : IsUnit (den (m*(A-D)) (m*(B-E)) k) := by
    apply series_den_unit <;> simp [m,A,B,D,E,qa,qb,qd,qe]
  have denI (k : ℕ) : IsUnit (den (m*D) (m*E) k) := by
    apply series_den_unit <;> simp [m,D,E,qa,qb,qd,qe]
  have sum := raw_scaleSum f a n hn A B D E (inverseDen (m*D) (m*E)) J inv
    (fun j => raw _) (fun k _ => Ring.mul_inverse_cancel _ (denI k))
  have pair := prefactor_pair f a n hn odd A B D E J inv (fun j => pre _) (denH _) (denH _)
  let I := inverseDen (m*D) (m*E)
  let L := inverseDen (m*(A-D)) (m*(B-E))
  have eq (k : ℕ) : rescale (N:K) (Y w k)=pref k (m*A) (m*B) L*rawSum (m*A) (m*B) I k := by
    have mapD := map_deform (rescale (N:K)) (C w) (X:K⟦X⟧) k
      (regular_series w k (fun j pos _ => (Nat.cast_ne_zero.mpr pos.ne').isUnit))
    rw [field_value] at mapD
    have rc : rescale (N:K) (C w)=C w := by
      ext j
      cases j <;> simp [coeff_rescale]
    rw [mapD,rc,rescale_X]
    have pars : qa (C w) (C (N:K)*X)=m*A ∧ qb (C w) (C (N:K)*X)=m*B ∧
      qd (C w) (C (N:K)*X)=m*D ∧ qe (C w) (C (N:K)*X)=m*E := by
      simp [A,B,D,E,m,qa,qb,qd,qe]; refine ⟨?_,?_,?_,?_⟩ <;> ring
    simp only [deform,pars.1,pars.2.1,pars.2.2.1,pars.2.2.2,←mul_sub,I,L]
  rw [eq,eq]
  conv_rhs => lhs; rw [←hn]
  dsimp only at sum pair
  dsimp only [triangularVector]
  change (_,_)= (pref (n+1) (m*A) (m*B) L * _,pref n (m*A) (m*B) L * _)
  rw [pair.1,pair.2,sum.1,sum.2]
  exact Prod.ext (by ring) rfl

#print axioms series_vector_eq
end AperyTowerHarmonic
