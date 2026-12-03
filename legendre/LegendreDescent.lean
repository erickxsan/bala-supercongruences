import LegendreMoments
import Arithmetic

namespace LegendrePowers
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

theorem choose_scale (hp5 : 5 ≤ p) (n j : ℕ) :
    ((p*n).choose (p*j) : ℤ) ≡ (n.choose j : ℤ) [ZMOD (p : ℤ)^3] := by
  by_cases hj : j = 0
  · simp [hj, Int.ModEq.refl]
  rcases lt_trichotomy n j with hlt | rfl | hgt
  · simp [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt
      (Nat.mul_lt_mul_of_pos_left hlt hp.out.pos), Int.ModEq.refl]
  · simp [Int.ModEq.refl]
  · have h := OeisA363986Part23.kazandzidis_pow hp.out hp5 j (n-j) (by omega) (by omega)
    rw [Nat.add_sub_of_le hgt.le] at h
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    rw [mul_comm p n, mul_comm p j]
    exact dvd_trans (pow_dvd_pow _ (by omega)) h

def U (n i : ℕ) : ℤ := if i=0 then 0 else h n i

theorem U_scale (hp5 : 5 ≤ p) (n j : ℕ) :
    U (p*n) (p*j) ≡ U n j [ZMOD (p : ℤ)^3] := by
  by_cases hj : j=0
  · simp [U, hj, Int.ModEq.refl]
  simp only [U, if_neg hj, if_neg (mul_ne_zero hp.out.ne_zero hj), h, ← Nat.mul_add]
  exact (choose_scale hp5 n j).mul (choose_scale hp5 (n+j) j)

private theorem off_choose {n j : ℕ} (hn : p ∣ n) (hj : ¬p ∣ j) :
    (p : ℤ)^2 ∣ ((p*n).choose j : ℤ) := by
  have hv := OeisA363986Part23.padicValNat_choose_ge hp.out (A:=p*n) (B:=j)
  by_cases hle : j ≤ p*n
  · have hj0 : 0 < j := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hj
    have hn0 : p*n ≠ 0 := by omega
    have hs : p^2 ∣ p*n := by simpa [pow_two] using Nat.mul_dvd_mul_left p hn
    have hab := (padicValNat_dvd_iff_le hn0).mp hs
    have hb := hv hj0 hle
    rw [padicValNat.eq_zero_of_not_dvd hj, Nat.sub_zero] at hb
    exact_mod_cast ((padicValNat_dvd_iff_le (Nat.choose_pos hle).ne').mpr (hab.trans hb))
  · simp [Nat.choose_eq_zero_of_lt (by omega : p*n < j)]

private theorem off_U {n j : ℕ} (hn : p ∣ n) (hj : ¬p ∣ j) :
    (p : ℤ)^2 ∣ U (p*n) j := by
  simp only [U]
  split_ifs
  · exact dvd_zero _
  · exact dvd_mul_of_dvd_left (off_choose hn hj) _

theorem convolution (n r j : ℕ) :
    coeff n (r+1) j = ∑ i ∈ range (j+1), U n i * coeff n r (j-i) := by
  rw [sum_range_succ', coeff]
  simp [U, Nat.sub_sub, add_comm 1]

/-- A sum on the multiples of p can be read at the smaller scale. -/
theorem sum_grid (J : ℕ) (f g : ℕ → ℤ) (m : ℤ)
    (onGrid : ∀ i ≤ J, f (p*i) ≡ g i [ZMOD m])
    (offGrid : ∀ i ≤ p*J, ¬ p ∣ i → f i ≡ 0 [ZMOD m]) :
    (∑ i ∈ range (p*J+1), f i) ≡ ∑ i ∈ range (J+1), g i [ZMOD m] := by
  let s := (range (J+1)).image (fun i => p*i)
  have hs : s ⊆ range (p*J+1) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (by simpa using hi)))
  rw [← Finset.sum_sdiff hs]
  have hz : (∑ i ∈ range (p*J+1) \ s, f i) ≡ 0 [ZMOD m] := by
    apply Int.modEq_zero_iff_dvd.mpr
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
    have hi' : i ≤ p*J := by simpa using h1
    apply Int.modEq_zero_iff_dvd.mp (offGrid i hi' _)
    rintro ⟨a,rfl⟩
    exact h2 (mem_image.mpr ⟨a,mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_of_mul_le_mul_left hi' hp.out.pos)),rfl⟩)
  rw [show (∑ i ∈ s, f i) = ∑ i ∈ range (J+1), f (p*i) by
    apply sum_image; exact fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.out.pos h]
  simpa using hz.add (Int.ModEq.sum (fun i hi => onGrid i (by simpa using hi)))

private theorem two_factors {a b : ℤ} (ha : (p : ℤ)^2 ∣ a) (hb : (p : ℤ)^2 ∣ b) :
    a*b ≡ 0 [ZMOD (p : ℤ)^3] := by
  apply Int.modEq_zero_iff_dvd.mpr
  exact dvd_trans (pow_dvd_pow _ (by decide : 3 ≤ 2+2)) (pow_add (p : ℤ) 2 2 ▸ mul_dvd_mul ha hb)

private theorem off_coeff {n : ℕ} (hn : p ∣ n) (r j : ℕ) (hj : ¬ p ∣ j) :
    (p : ℤ)^2 ∣ coeff (p*n) r j := by
  induction r generalizing j with
  | zero =>
    have hj0 : j ≠ 0 := fun hh => hj (hh ▸ dvd_zero _)
    simp [coeff, hj0]
  | succ r ih =>
    rw [convolution]
    apply Finset.dvd_sum
    intro i hi
    by_cases hd : p ∣ i
    · apply dvd_mul_of_dvd_right (ih _ _) _
      intro h'
      exact hj (Nat.sub_add_cancel (by simpa using hi : i ≤ j) ▸ dvd_add h' hd)
    · exact dvd_mul_of_dvd_left (off_U hn hd) _

private theorem scale_coeff (hp5 : 5 ≤ p) {n : ℕ} (hn : p ∣ n) (r j : ℕ) :
    coeff (p*n) r (p*j) ≡ coeff n r j [ZMOD (p : ℤ)^3] := by
  induction r generalizing j with
  | zero => simp [coeff, hp.out.ne_zero, Int.ModEq.refl]
  | succ r ih =>
    rw [convolution, convolution]
    apply sum_grid
    · intro i _
      rw [← Nat.mul_sub]
      exact (U_scale hp5 n i).mul (ih _)
    · intro i hi hnd
      apply two_factors (off_U hn hnd) (off_coeff hn _ _ _)
      intro hd
      exact hnd ((Nat.dvd_sub_iff_right hi (dvd_mul_right p j)).mp hd)

theorem moment_descent_square (hp5 : 5 ≤ p) {n : ℕ} (hn : p ∣ n) (r : ℕ) :
    moment (p*n) r ≡ moment n r [ZMOD (p : ℤ)^3] := by
  apply sum_grid
  · intro i _
    exact (choose_scale hp5 n i).mul (scale_coeff hp5 hn r i)
  · intro i _ hnd
    exact two_factors (off_choose hn hnd) (off_coeff hn r i hnd)

end LegendrePowers