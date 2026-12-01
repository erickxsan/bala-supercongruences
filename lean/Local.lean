import Whipple
namespace OMA.S_oeis_a363984
open Whipple

lemma choose_mass_identity (x : ℤ) {k : ℕ} (hk : 0 < k) :
    (k:ℤ) * Ring.choose x k = x * Ring.choose (x-1) (k-1) := by
  simpa [nsmul_eq_mul] using Ring.choose_smul_choose x (show 1 ≤ k from hk)

lemma E_mass_identity (x : ℤ) {k : ℕ} (hk : 0 < k) :
    (k:ℤ) * E x k = -x * P (-x) (k-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h := choose_mass_identity x (Nat.succ_pos n)
  simp only [Nat.add_one_sub_one] at h ⊢
  rw [P, show -x+(n:ℤ) = -(x-n) by ring, Ring.choose_neg]
  simp only [show x-(n:ℤ)+n-1=x-1 by ring, E, pow_succ]
  change _ = -x * (((Int.negOnePow n : ℤˣ) : ℤ) * _)
  rw [Int.coe_negOnePow_natCast]
  linear_combination -((-1:ℤ)^n)*h

lemma P_step (x : ℤ) {k : ℕ} (hk : 0 < k) :
    (k:ℤ) * (P x k - P x (k-1)) = x * P x (k-1) := by
  have h := choose_mass_identity (x+k) hk
  have hc : ((k-1:ℕ):ℤ) = k-1 := by omega
  simp only [P, hc, ← add_sub_assoc]
  linear_combination h

lemma E_mass {p d k : ℕ} {x : ℤ} (hp : p.Prime)
    (hk : 0 < k) (hx : (p:ℤ)^d ∣ x) :
    (p:ℤ)^(d-padicValNat p k) ∣ E x k := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hz : E x k = 0
  · simp [hz]
  have hd : (p:ℤ)^d ∣ (k:ℤ)* E x k := by
    rw [E_mass_identity x hk, neg_mul]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left hx _)
  have hk' : (k:ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  have hv := ((padicValInt_dvd_iff _ _).mp hd).resolve_left (mul_ne_zero hk' hz)
  rw [padicValInt.mul hk' hz, padicValInt.of_nat] at hv
  exact (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))

#print axioms E_mass
#print axioms P_step
end OMA.S_oeis_a363984
