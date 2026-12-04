import AperyRank

namespace AperyTowerRank
open Matrix AperyRank

/-- A congruence perturbation of a matrix injective over the residue field
detects all digits of an integral column, at every finite precision. -/
theorem lift_kernel {m n p : ℕ} [Fact p.Prime] (Y : Matrix (Fin m) (Fin n) ℤ)
    (H : Matrix (Fin m) (Fin n) (ZMod p))
    (hY : Y.map (Int.castRingHom (ZMod p))=H)
    (hinj : ∀ v, H *ᵥ v = 0 → v=0) (N : ℕ) (x : Fin n → ℤ)
    (hy : ∀ i, (p:ℤ)^N ∣ (Y *ᵥ x) i) : ∀ j, (p:ℤ)^N ∣ x j := by
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
    have dx : ∀ j, (p:ℤ) ∣ x j := by
      have hx := hinj (fun j => (x j:ZMod p)) (by
        rw [←hY]
        funext i
        change ∑ j, ((Y i j:ℤ):ZMod p)*(x j:ZMod p)=0
        have dd := dvd_trans (show (p:ℤ)∣(p:ℤ)^(N+1) by rw [pow_succ]; exact dvd_mul_left ..) (hy i)
        have z := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr dd
        simpa only [mulVec,dotProduct,Int.cast_sum,Int.cast_mul] using z)
      intro j
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrFun hx j)
    choose v hv using dx
    have elem (i : Fin m) : (Y *ᵥ x) i=(p:ℤ)*(Y *ᵥ v) i := by
      simp only [mulVec,dotProduct,hv,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring
    have pn : (p:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have dv := ih v (fun i => by
      have h := hy i
      rw [pow_succ',elem] at h
      exact (mul_dvd_mul_iff_left pn).mp h)
    intro j
    rw [pow_succ',hv]
    exact mul_dvd_mul_left _ (dv j)

theorem ordinary_rows {p : ℕ} [Fact p.Prime] (hp : 11≤p)
    (Y : Matrix (Fin 11) (Fin 10) ℤ)
    (hY : Y.map (Int.castRingHom (ZMod p)) = integerRows.map (Int.castRingHom (ZMod p)))
    (N : ℕ) (x : Fin 10 → ℤ) (h : ∀ i, (p:ℤ)^N ∣ (Y *ᵥ x) i) :
    ∀ j, (p:ℤ)^N ∣ x j := lift_kernel Y _ hY (prime_kernel p hp) N x h

theorem exceptional_rows (Y : Matrix (Fin 20) (Fin 20) ℤ)
    (hY : Y.map (Int.castRingHom (ZMod 7)) = exceptionalRows)
    (N : ℕ) (x : Fin 20 → ℤ) (h : ∀ i, (7:ℤ)^N ∣ (Y *ᵥ x) i) :
    ∀ j, (7:ℤ)^N ∣ x j := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact lift_kernel Y _ hY exceptional_kernel N x h

#print axioms ordinary_rows
#print axioms exceptional_rows
end AperyTowerRank
