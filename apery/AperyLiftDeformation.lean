import AperyLiftCyclotomic
import AperyLiftData

namespace AperyLiftDeformation
open Finset AperyVariation AperyEndpoint AperyContiguous AperyLiftTelescoping PowerSeries
open scoped PowerSeries
variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def inverseDen (d e : R) (i : ℕ) := Ring.inverse (den d e i)

noncomputable def deform (w x : R) (n : ℕ) : R :=
  let a := qa w x
  let b := qb w x
  let d := qd w x
  let e := qe w x
  pref n a b (inverseDen (a-d) (b-e))*rawSum a b (inverseDen d e) n

structure Regular (w x : R) (n : ℕ) : Prop where
  raw : ∀ i≤n, IsUnit (den (qd w x) (qe w x) i)
  pref : IsUnit (den (qa w x-qd w x) (qb w x-qe w x) n)

theorem map_inverse (f : R →+* S) {u : R} (hu : IsUnit u) :
    f (Ring.inverse u)=Ring.inverse (f u) := by
  apply (hu.map f).mul_left_cancel
  rw [←map_mul,Ring.mul_inverse_cancel u hu,map_one,Ring.mul_inverse_cancel _ (hu.map f)]

theorem map_den (f : R →+* S) (d e : R) (i : ℕ) :
    f (den d e i)=den (f d) (f e) i := by simp [den,rising_map]

theorem map_deform (f : R →+* S) (w x : R) (n : ℕ) (reg : Regular w x n) :
    f (deform w x n)=deform (f w) (f x) n := by
  let a := qa w x
  let b := qb w x
  let d := qd w x
  let e := qe w x
  have par : qa (f w) (f x)=f a ∧ qb (f w) (f x)=f b ∧
      qd (f w) (f x)=f d ∧ qe (f w) (f x)=f e := by simp [a,b,d,e,qa,qb,qd,qe]
  have I (u v : R) (k : ℕ) (h : IsUnit (den u v k)) :
      f (inverseDen u v k)=inverseDen (f u) (f v) k := by rw [inverseDen,map_inverse f h,map_den]; rfl
  simp only [deform,par.1,par.2.1,par.2.2.1,par.2.2.2]
  change f (pref n a b (inverseDen (a-d) (b-e))*rawSum a b (inverseDen d e) n)=_
  simp only [pref,map_mul,map_pow,map_neg,map_one,map_den,I (a-d) (b-e) n reg.pref,map_sub,rawSum,map_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp only [raw,bin,map_mul,map_pow,map_neg,map_one,map_natCast,rising_map,map_add,
    I d e i (reg.raw i (by have := mem_range.mp hi; omega))]

theorem regular_series (w : R) (n : ℕ) (hu : ∀ j, 0<j → j≤n → IsUnit (j:R)) :
    Regular (C w) (X:R⟦X⟧) n := by
  have fac (k : ℕ) (hk : k≤n) : IsUnit (k.factorial:R) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.factorial_succ,Nat.cast_mul]; exact (hu _ (by omega) hk).mul (ih (by omega))
  have dc (d e : R⟦X⟧) (hd : constantCoeff d=0) (he : constantCoeff e=0) (k : ℕ) (hk : k≤n) :
      IsUnit (den d e k) := by
    have v (y : R⟦X⟧) (hy : constantCoeff y=0) :
        ∀ j : ℕ, constantCoeff (rising (1+y) j)=(j.factorial:R) := by
      intro j
      induction j with
      | zero => simp [rising]
      | succ j ih => rw [rising_succ,map_mul,ih,Nat.factorial_succ,Nat.cast_mul]
                     simp [hy]; ring
    rw [isUnit_iff_constantCoeff,den,map_mul,v d hd,v e he]
    exact (fac k hk).mul (fac k hk)
  constructor
  · intro i hi; apply dc _ _ _ _ i hi <;> simp [qd,qe,qa,qb]
  · apply dc _ _ _ _ n le_rfl <;> simp [qd,qe,qa,qb]

theorem field_value {K : Type*} [Field K] [CharZero K] (w : K) (n : ℕ) :
    deform (C w) (X:K⟦X⟧) n=Y w n := by
  let a := qa (C w) (X:K⟦X⟧)
  let b := qb (C w) (X:K⟦X⟧)
  let d := qd (C w) (X:K⟦X⟧)
  let e := qe (C w) (X:K⟦X⟧)
  have reg := regular_series w n (fun j hj _ => (Nat.cast_ne_zero.mpr hj.ne').isUnit)
  have I (u v : K⟦X⟧) (i : ℕ) (hu : IsUnit (den u v i)) :
      inverseDen u v i=(den u v i)⁻¹ := by
    apply hu.mul_left_cancel
    rw [inverseDen,Ring.mul_inverse_cancel _ hu,PowerSeries.mul_inv_cancel _ ((isUnit_iff_constantCoeff.mp hu).ne_zero)]
  change pref n a b (inverseDen (a-d) (b-e))*rawSum a b _ n=_
  have hy := mapped_Y (RingHom.id _) w n
  simp only [RingHom.id_apply] at hy
  rw [hy]
  change pref n a b _*rawSum a b _ n=(-1)^n*den a b n*(den (a-d) (b-e) n)⁻¹*_
  rw [pref,I _ _ _ reg.pref]
  congr 1
  apply sum_congr rfl; intro i hi
  dsimp only [raw,bin]
  rw [I d e i (reg.raw _ (by have := mem_range.mp hi; omega))]
  change _ = (-1)^i*(n.choose i:K⟦X⟧)*(rising (_+1+a) i*rising (_+1+b) i)*(den d e i)⁻¹
  ring

#print axioms map_deform
#print axioms field_value
end AperyLiftDeformation
