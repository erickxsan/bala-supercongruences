import AperyLiftEndpoints
import AperyLiftDeformation

namespace AperyLiftCombine
open AperyLiftTelescoping AperyLiftWeights AperyEndpoint AperyVariation AperyLiftDeformation
variable {R : Type*} [CommRing R]

theorem cancel_with_inverse {x y t i : R} (h : x*t=y) (hi : t*i=1) : x=y*i := by
  linear_combination (norm := ring) i*h-x*hi

theorem cancel_certificate (m b K G g D S T F det di U L W J main aux P : R)
    (m2 : m^2=0) (deti : det*di=1)
    (raw : (1-m)*det*D=(1-m)*(G*((-b*det-K*U)*S+K*L+
      K*(U-L-(m-1)*W)*F-K*J*T)+g*det))
    (hm : (-b-K*(U*di))*S=(-b-K*(U*di))*main)
    (ht : K*(J*di)*T=K*(J*di)*aux)
    (hg : g = -G*K*P) :
    D=G*((-b-K*(U*di))*main-K*P+K*(L*di)+K*((U*di)-(L*di)-(m-1)*(W*di))*F-
      K*(J*di)*aux) := by
  have un : IsUnit (1-m) := isUnit_iff_exists_inv.mpr ⟨1+m,by linear_combination -m2⟩
  rw [mul_assoc (1-m)] at raw
  have eq := un.mul_left_cancel raw
  linear_combination (norm := ring) di*eq - (D+G*b*S-g)*deti + G*hm - G*ht + hg

theorem fifth_of_dvd {s x : R} (hs : s^5=0) (h : s∣x) : x^5=0 := by
  obtain ⟨t,rfl⟩ := h
  rw [mul_pow,hs,zero_mul]

theorem den_regular {s d e : R} (hs : s^5=0) (hd : s∣d) (he : s∣e)
    (k : ℕ) (J : ℕ → R) (hu : ∀ i<k, (i+1:R)*J i=1) : IsUnit (den d e k) := by
  have r (a : R) (ha : s∣a) : IsUnit (rising (1+a) k) := by
    induction k with
    | zero => simp [rising]
    | succ k ih =>
      rw [rising_succ,show 1+a+k=(k+1:R)+a by ring]
      exact (ih (fun i hi => hu i (by omega))).mul
        ((show IsNilpotent a from ⟨5,fifth_of_dvd hs ha⟩).isUnit_add_left_of_commute
          (isUnit_iff_exists_inv.mpr ⟨J k,hu k (by omega)⟩) (Commute.all ..))
  exact (r d hd).mul (r e he)

#print axioms cancel_certificate
end AperyLiftCombine
