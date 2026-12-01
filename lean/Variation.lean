import Blocks
import Local

namespace OMA.S_oeis_a363984
open Finset Whipple A363990LocalVariation A363983 A363983Half

def Interior (q L i : ℕ) : Prop := L*q < i ∧ i < (L+1)*q

lemma variation {p r t L i j a : ℕ} (hp : p.Prime) (htr : t≤r)
    (f : ℕ → ℤ) (ha : a≤1)
    (step : ∀ l : ℕ, 0 < l → (p:ℤ)^r ∣ (l:ℤ)*(f l-f (l-1)))
    (hi : Interior (p^t) L i) (hj : Interior (p^t) L j) :
    f (i-a) ≡ f (j-a) [ZMOD (p:ℤ)^(r-t+1)] := by
  have forward (u v : ℕ) (hu : L*p^t < u) (hv : v < (L+1)*p^t) (huv : u≤v) :
      f (u-a) ≡ f (v-a) [ZMOD (p:ℤ)^(r-t+1)] := by
    induction v, huv using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      apply (ih (by omega)).trans
      apply Int.modEq_iff_dvd.mpr
      let l := n+1-a
      have hl0 : L*p^t < l := by dsimp [l]; omega
      have hl1 : l < (L+1)*p^t := by dsimp [l]; omega
      have he := cancel_from_interior hp (by omega : l ≠ 0) htr
        (interior_not_dvd (pow_pos hp.pos t) hl0 hl1) (step l (by omega))
      simpa only [show l-1 = n-a by dsimp [l]; omega] using he
  rcases le_total i j with h|h
  · exact forward i j hi.1 hj.2 h
  · exact (forward j i hj.1 hi.2 h).symm

lemma P_variation {p r t L i j a : ℕ} {z : ℤ} (hp : p.Prime) (htr : t≤r)
    (hz : (p:ℤ)^r ∣ z) (ha : a≤1) (hi : Interior (p^t) L i) (hj : Interior (p^t) L j) :
    P z (i-a) ≡ P z (j-a) [ZMOD (p:ℤ)^(r-t+1)] := by
  apply variation hp htr _ ha _ hi hj
  intro l hl
  rw [P_step z hl]
  exact dvd_mul_of_dvd_left hz _

lemma choose_variation {p r t L i j a b : ℕ} (hp : p.Prime) (htr : t≤r)
    (hb : p^r ∣ b) (ha : a≤1) (hi : Interior (p^t) L i) (hj : Interior (p^t) L j) :
    ((i-a).choose b:ℤ) ≡ ((j-a).choose b:ℤ) [ZMOD (p:ℤ)^(r-t+1)] := by
  apply variation hp htr (fun l => (l.choose b:ℤ)) ha _ hi hj
  intro l hl
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  simp only [Nat.add_one_sub_one]
  rw [choose_top_step]
  exact dvd_mul_of_dvd_left (by exact_mod_cast hb) _

lemma prefix_cancel {p r N:ℕ} (hp:p.Prime) (hp5:5≤p) (hr:1≤r)
    (hN:p^r∣N) (W:ℕ→ℤ)
    (hvar : ∀ t, 1≤t → t≤r → ∀ L i j, i<N → j<N →
      Interior (p^t) L (2*i) → Interior (p^t) L (2*j) →
      W i ≡ W j [ZMOD (p:ℤ)^(r-t+1)]) :
    (p:ℤ)^r ∣ ∑ k ∈ (range N).filter (fun k => ¬p∣k), W k*(inverseLift p r k)^2 := by
  classical
  let V := fun k => if k<N then W k else 0
  obtain ⟨m,hm⟩ := hN
  have vvar (t) (ht : 1≤t) (htr : t≤r) (L i j) (hi : Interior (p^t) L (2*i))
      (hj : Interior (p^t) L (2*j)) : (p:ℤ)^(r-t+1) ∣ V i-V j := by
    have hcut : p^t ∣ 2*N := (pow_dvd_pow p htr).trans (dvd_mul_of_dvd_right ⟨m,hm⟩ _)
    obtain ⟨c,hc⟩ := hcut
    have split : i<N ↔ j<N := by
      by_cases h : L<c
      · have hle := Nat.mul_le_mul_right (p^t) (show L+1≤c by omega)
        rw [Nat.mul_comm (p^t) c] at hc
        obtain ⟨_,hi⟩ := hi; obtain ⟨_,hj⟩ := hj; omega
      · have hle := Nat.mul_le_mul_right (p^t) (show c≤L by omega)
        rw [Nat.mul_comm (p^t) c] at hc
        obtain ⟨hi,_⟩ := hi; obtain ⟨hj,_⟩ := hj; omega
    by_cases h : i<N
    · simpa [V,h,split.mp h] using Int.modEq_iff_dvd.mp (hvar t ht htr L i j h (split.mp h) hi hj).symm
    · simp [V,h,mt split.mpr h]
  have hs := half_weighted_zero (M:=2*m) hp (by omega) hr V (doubledKernel p r)
    (doubledKernel_odd p r) (fun x hx => doubledKernel_dvd p r x hx hp hp5)
    (fun t ht htr L i j hi0 hi1 hj0 hj1 => vvar t ht htr L i j ⟨hi0,hi1⟩ ⟨hj0,hj1⟩)
    (by
      intro t ht b hb
      apply doubledKernel_block_dvd (L:=N) hp hp5 ht
      have bound := Nat.mul_le_mul_right (p^t) (show b+1≤(2*m)*p^(r-t) by omega)
      rwa [mul_assoc (2*m), ← pow_add, Nat.sub_add_cancel ht, show 2*m*p^r=2*N by rw [hm];ring] at bound)
  rw [show (2*m)*p^r=2*N by rw [hm];ring, doubled_sum_eq] at hs
  rw [←Nat.cast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  convert hs using 1
  apply sum_congr rfl
  intro k hk
  have hh := mem_filter.mp hk
  simp [V, mem_range.mp hh.1, kernel_eq_inverseLift hp hh.2]
#print axioms prefix_cancel
end OMA.S_oeis_a363984
