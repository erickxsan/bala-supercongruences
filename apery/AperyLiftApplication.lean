import AperyLiftModel
import AperyLiftSpecialization
import AperyLiftEndpoints
namespace AperyLiftApplication
open Finset AperyLiftModel AperyLiftPolynomial AperyLiftWeights AperyLiftSpecialization AperyLiftData
open AperyLiftTelescoping AperyLiftEvaluation AperyLiftLocal AperyReflection AperyEndpoint AperyContiguous

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

theorem parameters_dvd (V : Vars R) :
    let x := model V.m V.s V.w V.h V.g V.z
    V.s∣x.a ∧ V.s∣x.b ∧ V.s∣x.d ∧ V.s∣x.e := by
  intro x
  obtain ⟨a,b,d,e⟩ := coordinates V
  rw [a,b,d,e]
  dsimp only [AperyVariation.qa,AperyVariation.qb,AperyVariation.qd,AperyVariation.qe]
  exact ⟨dvd_mul_right ..,dvd_mul_right ..,dvd_sub (dvd_mul_right ..) (dvd_mul_right ..),
    dvd_sub (dvd_mul_right ..) (dvd_mul_right ..)⟩

theorem weighted (f : ModTwo p →+* R) (hp : 7≤p) (n : ℕ) (pn : n+2=p)
    (V : Vars R) (v : Valid V) (vm : V.m=(p:R)) (h₂ : moment (J f) (n+1) 2=2*V.m*V.h)
    (hz : doubleMoment (J f) (n+1)=V.z) :
    let x := model V.m V.s V.w V.h V.g V.z
    let N := n+1
    let r := -x.bstar-x.K*x.u
    let j := x.K*x.J
    ∀ I : ℕ → R, I 0=1 → (∀ i≤N, den x.d x.e i*I i=1) →
      r*rawSum x.a x.b I N = r*x.main ∧
      j*(∑ i ∈ range N, divided N x.a x.b I (J f) i) = j*x.aux := by
  intro x N r j I i0 hI
  have Nm : (N:R)+1=V.m := by rw [vm,←pn]; dsimp [N]; push_cast; ring
  have jinv (k : ℕ) (hk : k<N) : (k+1:R)*J f k=1 := regular f (by dsimp [N] at hk; omega)
  let M := Ideal.span ({V.m,V.s}:Set R)
  have mm : V.m∈M := Ideal.subset_span (by simp)
  have ss : V.s∈M := Ideal.subset_span (by simp)
  obtain ⟨da,db,dd,de⟩ := parameters_dvd V
  have mem {y : R} (h : V.s∣y) : y∈M := by obtain ⟨t,rfl⟩ := h; exact M.mul_mem_right _ ss
  have rm : r*x.num*V.m*V.s=0 := checks V v 5 (by decide)
  have rs : r*x.num*V.s*V.s=0 := checks V v 6 (by decide)
  have jm : j*x.num*V.m=0 := checks V v 7 (by decide)
  have js : j*x.num*V.s=0 := checks V v 8 (by decide)
  have j0 : j*V.m=0 := checks V v 9 (by decide)
  have nm : x.num=(V.m+x.a)*(V.m+x.b) := rfl
  have an : ∀ a∈M, ∀ b∈M, r*((N:R)+1+x.a)*(N+1+x.b)*a*b=0 := by
    rintro a ha b hb
    obtain ⟨u,t,rfl⟩ := Ideal.mem_span_pair.mp ha
    obtain ⟨y,z,rfl⟩ := Ideal.mem_span_pair.mp hb
    rw [Nm,mul_assoc r,←nm]
    linear_combination (norm := ring) r*x.num*u*y*v.m2+(u*z+t*y)*rm+t*z*rs
  have bn : ∀ a∈M, j*((N:R)+1+x.a)*(N+1+x.b)*a=0 := by
    rintro a ha
    obtain ⟨u,t,rfl⟩ := Ideal.mem_span_pair.mp ha
    rw [Nm,mul_assoc j,←nm]
    linear_combination (norm := ring) u*jm+t*js
  have m0 : (N:R)+1∈M := Nm ▸ mm
  have h3 : moment (J f) N 3=0 := by
    rw [show N=p-1 by dsimp [N]; omega,moments]
    exact (congrArg f (third_zero hp)).trans (map_zero _)
  constructor
  · have h := main_sum N x.a x.b x.d x.e r I (J f) M m0 (mem da) (mem db) (mem dd) (mem de)
      i0 jinv hI an
    dsimp only at h
    rw [Nm,h₂,hz,h3,mul_zero,sub_zero] at h
    exact h
  · have h := auxiliary_sum n x.a x.b x.d x.e j I (J f) M m0 (mem da) (mem db) (mem dd) (mem de)
      jinv hI bn
    change j*_ = j*divided N x.a x.b I (J f) 0+j*((N:R)+1+x.a)*(N+1+x.b)*_ at h
    rw [Nm,mul_assoc j,←nm] at h
    have tail := killed_tail f hp (j*x.num) (vm ▸ jm)
    rw [show p-2=n by omega] at tail
    rw [tail] at h
    let D := (1+x.d)*(1+x.e)
    have inv : D*invOne D=1 := sub_eq_zero.mp (checks V v 4 (by decide))
    have dz := AperyLiftEndpoints.divided_zero N x.a x.b x.d x.e I (J f) (hI 1 (by dsimp [N]; omega))
      (by simpa using jinv 0 (by dsimp [N]; omega))
    have dz' : divided N x.a x.b I (J f) 0=invOne D := by
      change _*D=1 at dz
      linear_combination (norm := ring) invOne D*dz-(divided N x.a x.b I (J f) 0)*inv
    rw [dz',nm] at h
    change _=j*(invOne D-10*x.a*x.b)
    linear_combination (norm := ring) h-10*(V.m+x.a+x.b)*j0

#print axioms weighted
end AperyLiftApplication
