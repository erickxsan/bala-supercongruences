import Units
import MixedWhipple

namespace OMA.S_oeis_a363983

/-- a(n) = Sum_{k = floor((n+1)/2)..n} (-1)^(n+k)*binomial(n,k)*binomial(n+k-1,k)*binomial(2*k,n). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc ((n + 1) / 2) n,
    (-1 : ℤ) ^ (n + k) * (n.choose k * (n + k - 1).choose k * (2 * k).choose n : ℕ)

end OMA.S_oeis_a363983

namespace Familia
open Finset OMA.S_oeis_a363984 OMA.S_oeis_a363984.Whipple

def A (u d : ℕ) : ℤ :=
  ∑ k ∈ range (u+d+1), (-1)^(u+d+k) *
    (((u+d).choose k * (u+k).choose k * k.choose d : ℕ) : ℤ) * b k

theorem A_axis_a (u : ℕ) : A u 0 = a u := by simp [A,a]
theorem A_axis_b (d : ℕ) : A 0 d = b d := by
  unfold A
  rw [sum_eq_single d]
  · simp [← two_mul, pow_mul]
  · intro k hk h
    have hk' : k < d := by simp at hk; omega
    simp [Nat.choose_eq_zero_of_lt hk']
  · simp

def weightedRow (x z : ℤ) (d j : ℕ) : ℤ :=
  (-1)^j * ∑ k ∈ Icc j (2*j), Ring.choose x k * P z k * (k.choose d : ℤ) *
    ((k.choose j * (k+j-1).choose j * (2*j).choose k : ℕ) : ℤ)

private def term (u d k j : ℕ) : ℤ :=
  (-1)^j * (((u+d).choose k * (u+k).choose k * k.choose d : ℕ) : ℤ) *
    ((k.choose j * (k+j-1).choose j * (2*j).choose k : ℕ) : ℤ)

lemma A_rows_of_product (u d H : ℕ) (hm : u+d ≤ H) (x z : ℤ)
    (hx : ∀ k, Ring.choose x k * P z k * (k.choose d : ℤ) = (((u+d).choose k * (u+k).choose k * k.choose d : ℕ) : ℤ)) :
    A u d = (-1)^(u+d) * ∑ j ∈ range (H+1), weightedRow x z d j := by
  classical
  have vanish (k j : ℕ) (h : u+d < k ∨ k < j ∨ 2*j < k) : term u d k j = 0 := by
    rcases h with h | h | h <;> simp [term, Nat.choose_eq_zero_of_lt h]
  calc
    A u d = (-1)^(u+d) * ∑ k ∈ range (u+d+1), ∑ j ∈ Icc ((k+1)/2) k, term u d k j := by
      unfold A b
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro j hj
      unfold term
      simp only [pow_add]
      rcases neg_one_pow_eq_or (R := ℤ) k with h | h <;> rw [h] <;> ring
    _ = (-1)^(u+d) * ∑ k ∈ range (u+d+1), ∑ j ∈ range (H+1), term u d k j := by
      congr 1
      apply sum_congr rfl
      intro k hk
      apply sum_subset
      · intro j hj
        simp only [mem_Icc, mem_range] at *
        omega
      · intro j hj hn
        simp only [mem_Icc] at hn
        apply vanish
        omega
    _ = _ := by
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro j hj
      simp only [weightedRow, mul_sum, hx]
      have ext (k : ℕ) : (-1 : ℤ)^j * ((((u+d).choose k * (u+k).choose k * k.choose d : ℕ) : ℤ) *
          ((k.choose j * (k+j-1).choose j * (2*j).choose k : ℕ) : ℤ)) = term u d k j := by
        unfold term
        ring
      simp_rw [ext]
      let all := range (u+d+1) ∪ Icc j (2*j)
      trans ∑ k ∈ all, term u d k j
      · apply sum_subset (subset_union_left)
        intro k _ hn
        apply vanish
        simp only [mem_range] at hn
        omega
      · symm
        apply sum_subset (subset_union_right)
        intro k _ hn
        apply vanish
        simp only [mem_Icc] at hn
        omega

theorem A_rows_pos (u d : ℕ) :
    A u d = (-1)^(u+d) * ∑ j ∈ range (u+d+1), weightedRow (u+d : ℕ) u d j := by
  apply A_rows_of_product _ _ _ le_rfl
  intro k
  unfold P
  rw [← Nat.cast_add, Ring.choose_natCast, Ring.choose_natCast, Nat.cast_mul, Nat.cast_mul]

theorem A_rows_neg (u d : ℕ) (hu : 0 < u) :
    A (u-1) d = (-1)^(u+d-1) * ∑ j ∈ range (u+d+1), weightedRow (-(u:ℤ)) (-(u+d:ℕ):ℤ) d j := by
  rw [show u+d-1 = (u-1)+d by omega]
  apply A_rows_of_product _ _ _ (by omega)
  intro k
  have h := Ring.choose_neg (u:ℤ) k
  unfold P
  rw [h, show (-(↑(u+d):ℤ)) + k = -((↑(u+d):ℤ)-k) by ring, Ring.choose_neg]
  simp only [show (u:ℤ)+k-1 = ↑(u-1+k) by omega,
    show (↑(u+d):ℤ)-k+k-1 = ↑(u-1+d) by omega, Ring.choose_natCast, Nat.cast_mul]
  rcases Int.units_eq_one_or (Int.negOnePow k) with h | h <;> simp [h, mul_comm]

open OeisA363986Part23 A363983

def weighted_highTerm (x z : ℤ) (d j k : ℕ) : ℤ :=
  E x k * P z k * (k.choose j:ℤ) * E (-(k:ℤ)) j * E ((2*j:ℕ):ℤ) k * (k.choose d : ℤ)

lemma weighted_high_scaled {p R j k : ℕ} {x z : ℤ} {d : ℕ} (hp : p.Prime) (hp5 : 5≤p)
    (hx : (p:ℤ)^R∣x) (hz : (p:ℤ)^R∣z) (hd : p^R∣d) (hj : p^R∣j) (hk0 : 0<k) :
    (p:ℤ)^(3*(R+1)) ∣ weighted_highTerm (x*p) (z*p) (d*p) (j*p) (k*p)-weighted_highTerm x z d j k := by
  let _ : Fact p.Prime := ⟨hp⟩
  let u := min R (padicValNat p k)
  have hu : u≤R := min_le_left .. 
  have hk : p^u∣k := (padicValNat_dvd_iff_le hk0.ne').mpr (min_le_right ..)
  have hj' := (pow_dvd_pow p hu).trans hj
  have hz' := (pow_dvd_pow (p:ℤ) hu).trans hz
  have h2 : (p:ℤ)^R∣((2*j:ℕ):ℤ) := by exact_mod_cast dvd_mul_of_dvd_right hj 2
  have h1 := E_rel hp hp5 ((pow_dvd_pow _ hu).trans hx) hk (Or.inl hx)
  have h3 := P_rel hp hp5 hz' hk (Or.inl hz)
  have h4 := choose_rel hp hp5 hk hj' (Or.inr (Or.inl hj))
  have hk' : (p:ℤ)^u∣-(k:ℤ) := dvd_neg.mpr (by exact_mod_cast hk)
  have h5 := E_rel hp hp5 hk' hj' (Or.inr (by exact_mod_cast hj : (p:ℤ)^R∣(j:ℤ)))
  have h6 := E_rel hp hp5 ((pow_dvd_pow _ hu).trans h2) hk (Or.inl h2)
  have h7 := choose_rel hp hp5 hk ((pow_dvd_pow _ hu).trans hd) (Or.inr (Or.inl hd))
  have hrel := ((((h1.mul h3).mul h4).mul h5).mul h6).mul h7
  have hs : R-padicValNat p k = R-u := by dsimp [u]; omega
  have em (y : ℤ) (hy : (p:ℤ)^R∣y) : (p:ℤ)^(R-u)∣E y k := by
    simpa only [hs] using E_mass hp hk0 hy
  have hm := mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (em x hx) (P z k)) (k.choose j:ℤ)) (E (-(k:ℤ)) j))
      (em _ h2)
  rw [← pow_add] at hm
  have he : 3*(R+1) = ((R-u)+(R-u))+(3+R+2*u) := by omega
  rw [he]
  apply int_dvd_of_pDvdRat
  have ht : Rel p (3+R+2*u) ((weighted_highTerm (x*p) (z*p) (d*p) (j*p) (k*p):ℤ):ℚ) ((weighted_highTerm x z d j k:ℤ):ℚ) := by
    simpa only [weighted_highTerm,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,neg_mul,
      ← Nat.mul_assoc] using hrel
  simpa only [Int.cast_sub] using ht.diff (pDvdRat_of_int _ (dvd_mul_of_dvd_left hm (k.choose d : ℤ)))

lemma weighted_row_high (x z : ℤ) (d : ℕ) {j : ℕ} (hj : 0<j) :
    weightedRow x z d j = (-1)^j * ∑ k ∈ range (2*j+1), weighted_highTerm x z d j k := by
  rw [weightedRow]
  congr 1
  trans ∑ k ∈ Icc j (2*j), weighted_highTerm x z d j k
  · apply sum_congr rfl
    intro k hk
    rw [weighted_highTerm, E_neg_nat _ _ (by omega), E, E, Ring.choose_natCast]
    push_cast
    rcases neg_one_pow_eq_or (R:=ℤ) k with h|h <;> rw [h] <;> ring
  · apply sum_subset
    · intro k hk; simp only [mem_Icc,mem_range] at *; omega
    · intro k hk hn
      simp only [mem_range, mem_Icc] at *
      simp [weighted_highTerm, Nat.choose_eq_zero_of_lt (by omega : k<j)]

def weighted_highWeight (x z : ℤ) (d j k : ℕ) : ℤ :=
  P (-x) (k-1) * P (-((2*j:ℕ):ℤ)) (k-1) * P z k *
  (k.choose j:ℤ) * ((k+j-1).choose j:ℤ) * (k.choose d : ℤ)

lemma weighted_high_units {p r j : ℕ} {x z : ℤ} {d : ℕ} (hp : p.Prime) (hp5 : 5≤p) (hr : 1≤r)
    (hx : (p:ℤ)^r∣x) (hz : (p:ℤ)^r∣z) (hd : p^r∣d) (hj : p^r∣j) (hj0 : 0<j) :
    (p:ℤ)^(3*r) ∣ ∑ k ∈ (range (2*j)).filter (fun k => ¬p∣k), weighted_highTerm x z d j k := by
  have h2 := dvd_mul_of_dvd_right hj 2
  have h2z : (p:ℤ)^r∣((2*j:ℕ):ℤ) := by exact_mod_cast h2
  have hfrac := frac_unit_cancel hp hp5 hr h2 (weighted_highWeight x z d j) id
    (by intro k _ h; exact ⟨h,by simp⟩) (by
      intro t ht htr L i k _ _ hi hk
      obtain ⟨il,iu⟩ := half_to_block hi.1 hi.2
      obtain ⟨kl,ku⟩ := half_to_block hk.1 hk.2
      have hI : Interior (p^t) (L/2) i := ⟨il,iu⟩
      have hK : Interior (p^t) (L/2) k := ⟨kl,ku⟩
      obtain ⟨c,hc⟩ := (pow_dvd_pow p htr).trans hj
      have hA := P_variation hp htr (dvd_neg.mpr hx) (by decide : 1≤1) hI hK
      have hB := P_variation hp htr (dvd_neg.mpr h2z) (by decide : 1≤1) hI hK
      have hC := P_variation hp htr hz (by decide : 0≤1) hI hK
      have hD := choose_variation hp htr hj (by decide : 0≤1) hI hK
      have hE := choose_variation hp htr hj (by decide : 1≤1) (hI.translate c) (hK.translate c)
      have hF := choose_variation hp htr hd (by decide : 0≤1) hI hK
      simpa only [weighted_highWeight,← hc,Nat.sub_zero] using (((((hA.mul hB).mul hC).mul hD).mul hE).mul hF))
  have hc := mul_dvd_mul hx h2z
  rw [←pow_add] at hc
  have hm := pDvdRat_mul (pDvdRat_of_int _ hc) hfrac
  rw [show r+r+r=3*r by omega] at hm
  apply int_dvd_of_pDvdRat
  convert hm using 1
  rw [Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro k hk
  have hu := (mem_filter.mp hk).2
  have hk0 : 0<k := Nat.pos_of_ne_zero (fun he => hu (he ▸ dvd_zero _))
  have h1 := E_mass_identity x hk0
  have h2' := E_mass_identity ((2*j:ℕ):ℤ) hk0
  have eqn : (k:ℤ)^2 * weighted_highTerm x z d j k = (x*((2*j:ℕ):ℤ)) * weighted_highWeight x z d j k := by
    rw [weighted_highTerm, weighted_highWeight, E_neg_nat _ _ (by omega)]
    linear_combination ((k.choose d:ℤ)*k*P z k*(k.choose j:ℤ)*((k+j-1).choose j:ℤ)*E ((2*j:ℕ):ℤ) k)*h1 -
      (k.choose d:ℤ)*x*P (-x) (k-1)*P z k*(k.choose j:ℤ)*((k+j-1).choose j:ℤ)*h2'
  have hq := congrArg (fun v : ℤ => (v:ℚ)) eqn
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast] at hq ⊢
  simp only [id_eq]
  field_simp
  linear_combination hq

lemma weighted_D_high {p R j : ℕ} {x z : ℤ} {d : ℕ} (hp : p.Prime) (hp5 : 5≤p)
    (hx : (p:ℤ)^R∣x) (hz : (p:ℤ)^R∣z) (hd : p^R∣d) (hj : p^R∣j) (hj0 : 0<j) :
    (p:ℤ)^(3*(R+1)) ∣ weightedRow (x*p) (z*p) (d*p) (j*p)-weightedRow x z d j := by
  have hjp := Nat.mul_pos hj0 hp.pos
  have hs : (-1:ℤ)^(j*p)=(-1:ℤ)^j := by
    rw [Nat.mul_comm, pow_mul, (hp.odd_of_ne_two (by omega)).neg_one_pow]
  rw [weighted_row_high _ _ _ hjp,weighted_row_high _ _ _ hj0, hs,← mul_sub]
  apply dvd_mul_of_dvd_right
  let f := weighted_highTerm (x*p) (z*p) (d*p) (j*p)
  let g := weighted_highTerm x z d j
  change _ ∣ ∑ k ∈ range (2*(j*p)+1), f k - ∑ k ∈ range (2*j+1), g k
  rw [←Nat.mul_assoc 2 j p, ← sum_filter_add_sum_filter_not _ (fun k => p∣k), multiples_sum _ _ _ hp.pos (by decide)]
  have huv : (p:ℤ)^(3*(R+1)) ∣ ∑ k ∈ (range (2*j*p+1)).filter (fun i => ¬p∣i), f k := by
    rw [sum_filter, sum_range_succ,if_neg (not_not_intro (dvd_mul_left p (2*j))),add_zero,←sum_filter,Nat.mul_assoc]
    apply weighted_high_units hp hp5 (by omega) _ _ _ _ hjp
    · rw [pow_succ]; exact mul_dvd_mul hx dvd_rfl
    · rw [pow_succ]; exact mul_dvd_mul hz dvd_rfl
    · rw [pow_succ]; exact mul_dvd_mul hd dvd_rfl
    · rw [pow_succ]; exact mul_dvd_mul hj dvd_rfl
  rw [add_sub_right_comm,←sum_sub_distrib]
  apply dvd_add _ huv
  apply Finset.dvd_sum
  intro k _
  by_cases h : k=0
  · subst k
    simp [f,g, weighted_highTerm, Nat.choose_eq_zero_of_lt hj0, Nat.choose_eq_zero_of_lt hjp]
  · exact weighted_high_scaled hp hp5 hx hz hd hj (Nat.pos_of_ne_zero h)

def weighted_lowTerm (x z : ℤ) (d j i : ℕ) : ℚ :=
  ((x:ℚ)/j) * ((P z j * E z i * E x (i+j) * P z (j-i) * P x (j-i-1) * ((2*j).choose d : ℤ):ℤ):ℚ)

lemma weighted_row_low {j : ℕ} (hj : 0<j) (x z : ℤ) (d : ℕ) (he : z=x-d) :
    (weightedRow x z d j:ℚ) = ∑ i ∈ range j, weighted_lowTerm x z d j i := by
  have eq := MixedWhipple.row_identity x d j hj
  change (j:ℤ)*weightedRow x (x-d) d j = _ at eq
  rw [←he] at eq
  unfold MixedWhipple.rhs at eq
  rw [←he] at eq
  have h := congrArg (fun a : ℤ => (a:ℚ)) eq
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_sum] at h
  apply (mul_left_cancel₀ (by exact_mod_cast hj.ne' : (j:ℚ) ≠ 0))
  rw [h, mul_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [weighted_lowTerm, Int.cast_mul, Int.cast_natCast]
  field_simp

lemma weighted_low_scaled {p R j i : ℕ} {x z : ℤ} {d : ℕ} (hp : p.Prime) (hp5 : 5≤p) (hx0 : x≠0)
    (hx : (p:ℤ)^R∣x) (hz : (p:ℤ)^R∣z) (hd : p^R∣d) (hj0 : 0<j) (hi : i<j) (hs : padicValNat p j≤R) :
    pDvdRat p (3*(R+1)) (weighted_lowTerm (x*p) (z*p) (d*p) (j*p) (i*p)-weighted_lowTerm x z d j i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let s := padicValNat p j
  let u := if i=0 then s else min s (padicValNat p i)
  have hu : u≤ s := by dsimp [u]; split <;> simp
  have hR : s≤R := hs
  have hj : p^s ∣ j := pow_padicValNat_dvd
  have hju := (pow_dvd_pow p hu).trans hj
  have hiu : p^u∣i := by
    by_cases h : i=0
    · rw [h]; exact dvd_zero _
    · exact (padicValNat_dvd_iff_le h).mpr (by simp [u,h])
  have hzu := (pow_dvd_pow (p:ℤ) (hu.trans hR)).trans hz
  have hxu := (pow_dvd_pow (p:ℤ) (hu.trans hR)).trans hx
  have hw := choose_rel hp hp5 (dvd_mul_of_dvd_right hju 2) ((pow_dvd_pow p (hu.trans hR)).trans hd) (Or.inr (Or.inl hd))
  have hP := P_rel hp hp5 hzu hju (Or.inl hz)
  have hE := E_rel hp hp5 hzu hiu (Or.inl hz)
  have hF := E_rel hp hp5 hxu (dvd_add hiu hju) (Or.inl hx)
  have hG := P_rel hp hp5 hzu (Nat.dvd_sub hju hiu) (Or.inl hz)
  have hH := P_prev_rel hp hp5 hxu (Nat.dvd_sub hju hiu) (Or.inl hx) hx0 (by omega)
  let b := P z j * E z i * E x (i+j) * P z (j-i) * P x (j-i-1) * ((2*j).choose d : ℤ)
  let v := if u=s then R-s else 2*(R-u)
  have em (y : ℤ) (hy : (p:ℤ)^R∣y) (k : ℕ) (h : ¬p^(u+1)∣k) : (p:ℤ)^(R-u)∣E y k := by
    have hk : k ≠ 0 := fun e => h (e ▸ dvd_zero _)
    have hh := mt (padicValNat_dvd_iff_le hk).mpr h
    exact (pow_dvd_pow _ (by omega : R-u ≤ R-padicValNat p k)).trans (E_mass hp (by omega) hy)
  have hnv : ¬p^(s+1) ∣ j := fun h => by have := (padicValNat_dvd_iff_le hj0.ne').mp h; dsimp [s] at this; omega
  have mass : (p:ℤ)^v ∣ E z i * E x (i+j) := by
    by_cases he : u=s
    · simp only [v,if_pos he,←he]
      by_cases hn : p^(u+1)∣i
      · have hnot : ¬p^(u+1)∣i+j := fun hd => hnv (by rw [←he]; simpa using Nat.dvd_sub hd hn)
        exact dvd_mul_of_dvd_right (em x hx _ hnot) _
      · exact dvd_mul_of_dvd_left (em z hz _ hn) _
    · have hia : i ≠ 0 := by intro h; simp [u,h] at he
      have hval : u=padicValNat p i := by dsimp [u] at *; simp only [if_neg hia] at *; omega
      have hn : ¬p^(u+1)∣i := fun hd => by have := (padicValNat_dvd_iff_le hia).mp hd; omega
      have hdj := (pow_dvd_pow p (by omega : u+1≤ s)).trans hj
      have hn' : ¬p^(u+1)∣i+j := fun hd => hn (by simpa using Nat.dvd_sub hd hdj)
      have hh := mul_dvd_mul (em z hz _ hn) (em x hx _ hn')
      simpa only [v,if_neg he,two_mul, pow_add] using hh
  have hb : (p:ℤ)^v∣b := by
    dsimp [b]; rw [mul_assoc (P z j) (E z i)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right mass _) _) _) _
  have hr := ((((hP.mul hE).mul hF).mul hG).mul hH).mul hw
  let big := P (z*p) (j*p) * E (z*p) (i*p) * E (x*p) ((i+j)*p) *
    P (z*p) ((j-i)*p) * P (x*p) ((j-i)*p-1) * (((2*j)*p).choose (d*p) : ℤ)
  have hrel : Rel p (3+R+2*u) (big:ℚ) (b:ℚ) := by simpa only [b,big,Int.cast_mul,Int.cast_natCast] using hr
  have pref := pDvdRat_div_nat hp hj0 (le_refl s) hR (pDvdRat_of_int _ hx)
  have hd := pDvdRat_mul pref (hrel.diff (pDvdRat_of_int _ hb))
  apply pDvdRat_mono (M2:=(R-s)+(v+(3+R+2*u))) (by dsimp [v]; split <;> omega)
  convert hd using 1
  simp only [weighted_lowTerm, ← Nat.add_mul, ← Nat.sub_mul, ← Nat.mul_assoc, Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
  rw [mul_div_mul_right _ _ (by exact_mod_cast hp.ne_zero : (p:ℚ)≠0)]
  dsimp only [b,big]
  push_cast
  ring

def weighted_lowWeight (x z : ℤ) (j i : ℕ) : ℤ :=
  P (-z) (i-1)*P (-x) (i+j-1)*P z (j-i)*P x (j-i-1)

lemma weighted_low_units {p r s j : ℕ} {x z : ℤ} {d : ℕ} (hp : p.Prime) (hp5 : 5≤p)
    (hs : 1≤ s) (hsr : s≤r) (hx : (p:ℤ)^r∣x) (hz : (p:ℤ)^r∣z) (hj0 : 0<j)
    (hj : padicValNat p j=s) :
    pDvdRat p (3*r) (∑ i ∈ (range j).filter (fun i => ¬p∣i), weighted_lowTerm x z d j i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hsj : p^s∣j := hj ▸ pow_padicValNat_dvd
  have hpj := (pow_dvd_pow p hs).trans hsj
  simp only [pow_one] at hpj
  have hzs := (pow_dvd_pow (p:ℤ) hsr).trans hz
  have hxs := (pow_dvd_pow (p:ℤ) hsr).trans hx
  have hf := frac_unit_cancel hp hp5 hs hsj (weighted_lowWeight x z j) (fun i => i+j) (by
    intro i _ hi
    refine ⟨fun h => hi (by simpa using Nat.dvd_sub h hpj),?_⟩
    simpa using (show (p:ℤ)^s∣(j:ℤ) by exact_mod_cast hsj)) (by
    intro t _ hts L i k hij hkj hi hk
    have hI : Interior (p^t) (L/2) i := half_to_block hi.1 hi.2
    have hK : Interior (p^t) (L/2) k := half_to_block hk.1 hk.2
    obtain ⟨c,hc⟩ := (pow_dvd_pow p hts).trans hsj
    rw [hc] at hij hkj
    have ha := P_variation hp hts (dvd_neg.mpr hzs) (by decide : 1≤1) hI hK
    have hb := P_variation hp hts (dvd_neg.mpr hxs) (by decide : 1≤1) (hI.translate c) (hK.translate c)
    have hd := P_variation hp hts hxs (by decide : 1≤1) (hI.reflect hij) (hK.reflect hkj)
    have he := P_variation hp hts hzs (by decide : 0≤1) (hI.reflect hij) (hK.reflect hkj)
    simpa only [weighted_lowWeight,←hc,Nat.sub_zero] using (((ha.mul hb).mul he).mul hd))
  have hzq := pDvdRat_of_int _ hz
  have hcoef := pDvdRat_mul (pDvdRat_div_nat hp hj0 hj.le hsr (pDvdRat_of_int _ hx))
    (pDvdRat_mul (pDvdRat_mul hzq (pDvdRat_of_int _ hx)) (pDvdRat_of_int_zero p (P z j * ((2*j).choose d : ℤ))))
  have h := pDvdRat_mul hcoef hf
  rw [show r-s+(r+r+0)+s=3*r by omega] at h
  convert h using 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi0 : 0 < i := Nat.pos_of_ne_zero (fun e => (mem_filter.mp hi).2 (e ▸ dvd_zero _))
  have e1 := congrArg (fun n : ℤ => (n:ℚ)) (E_mass_identity z hi0)
  have e2 := congrArg (fun n : ℤ => (n:ℚ)) (E_mass_identity x (by omega : 0 < i+j))
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_neg] at e1 e2
  simp only [weighted_lowTerm,weighted_lowWeight,Int.cast_mul,Int.cast_natCast]
  have hn : (i:ℚ) ≠ 0 := by positivity
  have hn' : ((i+j:ℕ):ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination ((2*j).choose d:ℚ)*((P z j:ℤ):ℚ)*(x:ℚ)*((E x (i+j):ℤ):ℚ)*((i+j:ℕ):ℚ)*((P z (j-i):ℤ):ℚ)*((P x (j-i-1):ℤ):ℚ)*e1 -
    ((2*j).choose d:ℚ)*((P z j:ℤ):ℚ)*(x:ℚ)*(z:ℚ)*((P (-z) (i-1):ℤ):ℚ)*((P z (j-i):ℤ):ℚ)*((P x (j-i-1):ℤ):ℚ)*e2

lemma weighted_D_low {p R j : ℕ} {x z : ℤ} {d : ℕ} (hp : p.Prime) (hp5 : 5≤p) (hx0 : x≠0)
    (hx : (p:ℤ)^R∣x) (hz : (p:ℤ)^R∣z) (hd : p^R∣d) (he : z=x-d) (hj : 0<j) (hs : padicValNat p j≤R) :
    (p:ℤ)^(3*(R+1))∣weightedRow (x*p) (z*p) (d*p) (j*p)-weightedRow x z d j := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hjp := Nat.mul_pos hj hp.pos
  apply int_dvd_of_pDvdRat
  rw [Int.cast_sub,weighted_row_low hjp _ _ _ (by rw [he]; push_cast; ring),weighted_row_low hj _ _ _ he]
  rw [← sum_filter_add_sum_filter_not _ (fun i => p∣i),
    show j*p=j*p+0 by omega, multiples_sum _ _ _ hp.pos (by decide)]
  simp only [Nat.add_zero]
  rw [add_sub_right_comm,←sum_sub_distrib]
  apply pDvdRat_add
  · apply pDvdRat_sum
    intro i hi
    exact weighted_low_scaled hp hp5 hx0 hx hz hd hj (mem_range.mp hi) hs
  · apply weighted_low_units hp hp5 (s:=padicValNat p j+1) (by omega) (by omega) _ _ hjp
    · rw [padicValNat.mul hj.ne' hp.ne_zero, padicValNat.self (by omega : 1<p)]
    · rw [pow_succ]; exact mul_dvd_mul hx dvd_rfl
    · rw [pow_succ]; exact mul_dvd_mul hz dvd_rfl

lemma weighted_D_all {p R j : ℕ} {x z : ℤ} {d : ℕ} (hp : p.Prime) (hp5 : 5≤p) (hx0 : x≠0)
    (hx : (p:ℤ)^R∣x) (hz : (p:ℤ)^R∣z) (hd : p^R∣d) (he : z=x-d) : (p:ℤ)^(3*(R+1))∣weightedRow (x*p) (z*p) (d*p) (j*p)-weightedRow x z d j := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hj : j=0
  · by_cases hd0 : d=0
    · simp [hj, hd0, weightedRow, P]
    · have hpos := Nat.pos_of_ne_zero hd0
      simp [hj, weightedRow, P, Nat.choose_eq_zero_of_lt hpos, Nat.choose_eq_zero_of_lt (Nat.mul_pos hpos hp.pos)]
  have hj0 := Nat.pos_of_ne_zero hj
  by_cases h : p^R∣j
  · exact weighted_D_high hp hp5 hx hz hd h hj0
  · exact weighted_D_low hp hp5 hx0 hx hz hd he hj0 (by have := mt (padicValNat_dvd_iff_le hj).mpr h; omega)

def weighted_fiberWeight (rev : Bool) (x z : ℤ) (v b j : ℕ) : ℤ :=
  if active rev b j then ((2*j).choose v:ℤ) * P z j * P (-(if rev then z else x)) (moving rev b j-1) *
    P z (gap rev b j) * P x (gap rev b j-1) else 0

lemma weighted_fiber_variation {p d b : ℕ} {x z : ℤ} {v : ℕ} (hp : p.Prime)
    (hx : (p:ℤ)^d∣x) (hz : (p:ℤ)^d∣z) (hv : p^d∣v) (hb : p^d∣b) (rev : Bool)
    (t : ℕ) (ht : t≤d) (L i j : ℕ)
    (hi : Interior (p^t) L (2*i)) (hj : Interior (p^t) L (2*j)) :
    weighted_fiberWeight rev x z v b i ≡ weighted_fiberWeight rev x z v b j [ZMOD (p:ℤ)^(d-t+1)] := by
  have ha : Interior (p^t) (L/2) i := half_to_block hi.1 hi.2
  have hk : Interior (p^t) (L/2) j := half_to_block hj.1 hj.2
  have hbt := (pow_dvd_pow p ht).trans hb
  obtain ⟨c,hc⟩ := (show p^t∣b from hbt)
  have side := block_side hbt ha hk
  have side2 := block_side hbt hi hj
  have ne (k : ℕ) (hh : Interior (p^t) (L/2) k) : b≠k := by
    intro e
    exact A363990LocalVariation.interior_not_dvd (pow_pos hp.pos t) hh.1 hh.2 (e ▸ hbt)
  have nia := ne i ha
  have nja := ne j hk
  have hs : active rev b i ↔ active rev b j := by
    cases rev <;> simp [active] <;> omega
  by_cases h : active rev b i
  · simp only [weighted_fiberWeight,if_pos h,if_pos (hs.mp h)]
    have hW := choose_variation hp ht hv (by decide : 0≤1) hi hj
    have hP := P_variation hp ht hz (by decide : 0≤1) ha hk
    cases rev with
    | false =>
      have h1 : b < i := h
      have h2 := side.mp h1
      rw [hc] at h1 h2
      have hm := P_variation hp ht (dvd_neg.mpr hx) (by decide : 1≤1) (ha.translate c) (hk.translate c)
      have hg := P_variation hp ht hz (by decide : 0≤1) (ha.shiftDown h1) (hk.shiftDown h2)
      have hf := P_variation hp ht hx (by decide : 1≤1) (ha.shiftDown h1) (hk.shiftDown h2)
      simpa only [moving,gap,Bool.false_eq_true,if_false,←hc,Nat.sub_zero,Nat.add_comm b] using
        ((((hW.mul hP).mul hm).mul hg).mul hf)
    | true =>
      have ⟨ha1,ha2⟩ : b<2*i ∧ i < b := h
      have ⟨hk1,hk2⟩ : b<2*j ∧ j < b := hs.mp h
      rw [hc] at ha1 ha2 hk1 hk2
      have hm := P_variation hp ht (dvd_neg.mpr hz) (by decide : 1≤1) (ha.reflect ha2) (hk.reflect hk2)
      have hg := P_variation hp ht hz (by decide : 0≤1) (hi.shiftDown ha1) (hj.shiftDown hk1)
      have hf := P_variation hp ht hx (by decide : 1≤1) (hi.shiftDown ha1) (hj.shiftDown hk1)
      simpa only [moving,gap,if_true,←hc,Nat.sub_zero] using ((((hW.mul hP).mul hm).mul hg).mul hf)
  · simp [weighted_fiberWeight,h,mt hs.mpr h]

def weighted_fiberTerm (rev : Bool) (x z : ℤ) (v b j : ℕ) : ℚ :=
  if active rev b j then weighted_lowTerm x z v j (if rev then b-j else b) else 0

lemma weighted_fiber_eq {p b j : ℕ} (hj : ¬p∣j) (rev : Bool) (x z : ℤ) (v : ℕ) :
    weighted_fiberTerm rev x z v b j = (-(x*(if rev then z else x)*E (if rev then x else z) b):ℤ) *
      ((weighted_fiberWeight rev x z v b j:ℚ)/(j*moving rev b j)) := by
  by_cases h : active rev b j
  · have jpos := nonzero_unit hj
    have extract (y : ℤ) (k : ℕ) (hk : 0<k) : ((E y k:ℤ):ℚ) =
        -(y:ℚ)*((P (-y) (k-1):ℤ):ℚ)/k := by
      apply (eq_div_iff (by exact_mod_cast hk.ne' : (k:ℚ)≠0)).mpr
      rw [mul_comm]
      exact_mod_cast E_mass_identity y hk
    cases rev with
    | false =>
      simp only [weighted_fiberTerm,weighted_fiberWeight,if_pos h,moving,gap,Bool.false_eq_true,if_false,
        weighted_lowTerm,Int.cast_natCast,Int.cast_mul,Int.cast_neg]
      rw [extract x (b+j) (by omega)]
      ring
    | true =>
      have ⟨h1,h2⟩ : b<2*j ∧ j < b := h
      simp only [weighted_fiberTerm,weighted_fiberWeight,if_pos h,moving,gap,if_true,
        weighted_lowTerm,Int.cast_natCast,Int.cast_mul,Int.cast_neg,
        show b-j+j=b by omega, show j-(b-j)=2*j-b by omega]
      rw [extract z (b-j) (by omega)]
      ring
  · simp [weighted_fiberTerm,weighted_fiberWeight,h]

lemma weighted_fiber_cancel {p r H b : ℕ} {x z : ℤ} {v : ℕ} (hp : p.Prime) (hp5 : 5≤p)
    (hr : 1≤r) (hx : (p:ℤ)^r∣x) (hz : (p:ℤ)^r∣z) (hv : p^r∣v) (hH : p^r∣H) (hb : p∣b) (rev : Bool) :
    pDvdRat p (3*r) (∑ j ∈ (range H).filter (fun j => ¬p∣j), weighted_fiberTerm rev x z v b j) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let d := if b=0 then r else min r (padicValNat p b)
  have hdr : d≤r := by dsimp [d]; split <;> simp
  have hd : 1≤d := by
    by_cases e : b=0
    · simpa [d,e] using hr
    · have hh := (padicValNat_dvd_iff_le e).mp (show p^1∣b by simpa using hb)
      simp [d,e,hr,hh]
  have hbd : p^d∣b := by
    by_cases e : b=0
    · simp [e]
    · exact (padicValNat_dvd_iff_le e).mpr (by simp [d,e])
  have hfix : (p:ℤ)^r∣(if rev then x else z) := by cases rev <;> assumption
  have hmov : (p:ℤ)^r∣(if rev then z else x) := by cases rev <;> assumption
  have hm : (p:ℤ)^(r-d)∣E (if rev then x else z) b := by
    by_cases e : b=0
    · simp [d,e]
    · simpa only [d,if_neg e,show r-min r (padicValNat p b)=r-padicValNat p b by omega] using E_mass hp (Nat.pos_of_ne_zero e) hfix
  let W := weighted_fiberWeight rev x z v b
  let sign : ℤ := if rev then -1 else 1
  have hfrac : pDvdRat p d (∑ j ∈ (range H).filter (fun j => ¬p∣j),
      (W j:ℚ)/(j*moving rev b j)) := by
    apply rat_sum_sub (g:=fun j => ((sign*W j:ℤ):ℚ)/((j:ℚ)*j))
    · intro j hj
      have hu := (mem_filter.mp hj).2
      by_cases h : active rev b j
      · apply frac_compare hp hu
        · cases rev with
          | false => exact fun hh => hu (by simpa [moving] using Nat.dvd_sub hh hb)
          | true =>
            have hh : j≤b := Nat.le_of_lt (show b<2*j ∧ j < b from h).2
            exact fun he => hu (by simpa [moving,Nat.sub_sub_self hh] using Nat.dvd_sub hb he)
        · have hz' : (p:ℤ)^d∣(b:ℤ) := by exact_mod_cast hbd
          cases rev with
          | false => simpa [sign,moving] using dvd_neg.mpr hz'
          | true =>
            have hh : j≤b := Nat.le_of_lt (show b<2*j ∧ j < b from h).2
            simpa [sign,moving,Nat.cast_sub hh] using hz'
      · simp [W,weighted_fiberWeight,h,pDvdRat_zero]
    · have hc := frac_unit_cancel hp hp5 hd ((pow_dvd_pow p hdr).trans hH) (fun j => sign*W j) id
        (by intro j _ hu; exact ⟨hu,by simp⟩) (by
          intro t _ ht L i j _ _ hi hj
          exact (Int.ModEq.refl sign).mul (weighted_fiber_variation hp ((pow_dvd_pow _ hdr).trans hx) ((pow_dvd_pow _ hdr).trans hz) ((pow_dvd_pow _ hdr).trans hv) hbd rev t ht L i j hi hj))
      simpa using hc
  have hcoef := dvd_neg.mpr (mul_dvd_mul (mul_dvd_mul hx hmov) hm)
  rw [←pow_add,←pow_add] at hcoef
  have h := pDvdRat_mul (pDvdRat_of_int _ hcoef) hfrac
  rw [show r+r+(r-d)+d=3*r by omega,mul_sum] at h
  convert h using 1
  apply sum_congr rfl
  intro j hj
  exact weighted_fiber_eq (mem_filter.mp hj).2 rev x z v

lemma weighted_both_units {p r j i : ℕ} {x z : ℤ} {v : ℕ} (hp : p.Prime) (hx : (p:ℤ)^r∣x) (hz : (p:ℤ)^r∣z)
    (hj : ¬p∣j) (hi : ¬p∣i) (hf : ¬p∣i+j) :
    pDvdRat p (3*r) (weighted_lowTerm x z v j i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have mass (y : ℤ) (hy : (p:ℤ)^r∣y) (k : ℕ) (hu : ¬p∣k) : (p:ℤ)^r∣E y k := by
    have h0 := nonzero_unit hu
    have hv : padicValNat p k = 0 := by
      have ht := mt (padicValNat_dvd_iff_le h0.ne').mpr (show ¬p^1∣k by simpa using hu)
      omega
    simpa [hv] using E_mass hp h0 hy
  have hm := mul_dvd_mul (mul_dvd_mul hx (mass z hz i hi)) (mass x hx _ hf)
  rw [←pow_add,←pow_add,show r+r+r=3*r by omega] at hm
  have h := pDvdRat_mul (pDvdRat_of_int _ (dvd_mul_of_dvd_left hm
    (P z j*P z (j-i)*P x (j-i-1)*((2*j).choose v : ℤ)))) (unit_inv hp hj)
  rw [Nat.add_zero] at h
  convert h using 1
  simp only [weighted_lowTerm,Int.cast_natCast,Int.cast_mul,div_eq_mul_inv]
  ring

lemma weighted_rows_partition {p H j : ℕ} (x z : ℤ) (v : ℕ) (he : z=x-v) (hj : j<H) (hu : ¬p∣j) :
    (weightedRow x z v j:ℚ) =
      (∑ b ∈ (range (2*H)).filter (fun b => p∣b), weighted_fiberTerm false x z v b j) +
      (∑ b ∈ (range (2*H)).filter (fun b => p∣b), weighted_fiberTerm true x z v b j) +
      ∑ i ∈ ((range j).filter (fun i => ¬p∣i)).filter (fun i => ¬p∣i+j), weighted_lowTerm x z v j i := by
  classical
  rw [weighted_row_low (nonzero_unit hu) _ _ _ he,←sum_filter_add_sum_filter_not (range j) (fun i => p∣i),
    ←sum_filter_add_sum_filter_not ((range j).filter (fun i => ¬p∣i)) (fun i => p∣i+j),
    ←add_assoc]
  congr 2
  · trans ∑ i ∈ (range j).filter (fun i => p∣i), weighted_fiberTerm false x z v i j
    · apply sum_congr rfl
      intro i hi
      simp [weighted_fiberTerm,active,mem_range.mp (mem_filter.mp hi).1]
    · apply sum_subset
      · intro i hi
        obtain ⟨hr,hp⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hr; omega),hp⟩
      · intro i hi hn
        have h : ¬i<j := fun h => hn (mem_filter.mpr ⟨mem_range.mpr h,(mem_filter.mp hi).2⟩)
        simp [weighted_fiberTerm,active,h]
  · let S := (range (2*H)).filter (fun b => p∣b)
    trans ∑ b ∈ S.filter (fun b => active true b j), weighted_fiberTerm true x z v b j
    · apply sum_nbij' (fun i => i+j) (fun b => b-j)
      · intro i hi
        simp only [mem_filter,mem_range] at hi
        have hpos := nonzero_unit hi.1.2
        simp only [S,mem_filter,mem_range,active,if_true]
        exact ⟨⟨by omega,hi.2⟩,by omega,by omega⟩
      · intro b hb
        simp only [S,mem_filter,mem_range,active,if_true] at hb
        have he : b-j+j=b := by omega
        simp only [mem_filter,mem_range,he]
        exact ⟨⟨by omega,fun hd => hu (by simpa [Nat.sub_sub_self (by omega : j≤b)] using Nat.dvd_sub hb.1.2 hd)⟩,hb.1.2⟩
      · intro _ _; omega
      · intro b hb; have := (show b<2*j ∧ j < b from (mem_filter.mp hb).2); omega
      · intro i hi
        simp only [mem_filter,mem_range] at hi
        have := nonzero_unit hi.1.2
        simp [weighted_fiberTerm,active,show i+j<2*j by omega,show j < i+j by omega]
    · apply sum_subset (filter_subset _ _)
      intro b hb hn
      have hh : ¬active true b j := fun h => hn (mem_filter.mpr ⟨hb,h⟩)
      simp [weighted_fiberTerm,hh]

lemma weighted_unit_rows {p r H : ℕ} {x z : ℤ} {v : ℕ} (hp : p.Prime) (hp5 : 5≤p)
    (hr : 1≤r) (hx : (p:ℤ)^r∣x) (hz : (p:ℤ)^r∣z) (hv : p^r∣v) (hH : p^r∣H) (he : z=x-v) :
    (p:ℤ)^(3*r)∣ ∑ j ∈ (range H).filter (fun j => ¬p∣j), weightedRow x z v j := by
  apply int_dvd_of_pDvdRat
  rw [Int.cast_sum]
  let J := (range H).filter (fun j => ¬p∣j)
  let B := (range (2*H)).filter (fun b => p∣b)
  have hc (rev : Bool) : pDvdRat p (3*r) (∑ j ∈ J, ∑ b ∈ B, weighted_fiberTerm rev x z v b j) := by
    rw [sum_comm]
    apply pDvdRat_sum
    intro b hb
    exact weighted_fiber_cancel hp hp5 hr hx hz hv hH (mem_filter.mp hb).2 rev
  rw [sum_congr rfl (fun j hj => weighted_rows_partition x z v he (mem_range.mp (mem_filter.mp hj).1) (mem_filter.mp hj).2)]
  simp only [sum_add_distrib]
  apply pDvdRat_add (pDvdRat_add (hc false) (hc true))
  apply pDvdRat_sum
  intro j hj
  apply pDvdRat_sum
  intro i hi
  exact weighted_both_units hp hx hz (mem_filter.mp hj).2 (mem_filter.mp (mem_filter.mp hi).1).2 (mem_filter.mp hi).2

#print axioms weighted_unit_rows
#print axioms weighted_D_all
#print axioms weighted_low_scaled
#print axioms weighted_D_high

lemma weighted_row_sum_step {p R N : ℕ} {x z : ℤ} {v : ℕ} (hp : p.Prime) (hp5 : 5≤p)
    (hx0 : x≠0) (hx : (p:ℤ)^R∣x) (hv : p^R∣v) (he : z=x-v) (hz : (p:ℤ)^R∣z) (hN : p^R∣N) :
    (∑ j ∈ range (N*p+1), weightedRow (x*p) (z*p) (v*p) j) ≡ (∑ j ∈ range (N+1), weightedRow x z v j)
      [ZMOD (p:ℤ)^(3*(R+1))] := by
  symm
  apply Int.modEq_iff_dvd.mpr
  rw [←sum_filter_add_sum_filter_not _ (fun j => p∣j),multiples_sum _ _ _ hp.pos (by decide),
    add_sub_right_comm,←sum_sub_distrib]
  apply dvd_add
  · apply dvd_sum
    intro j _
    exact weighted_D_all hp hp5 hx0 hx hz hv he
  · rw [sum_filter,sum_range_succ,if_neg (not_not_intro (dvd_mul_left p N)),add_zero,←sum_filter]
    apply weighted_unit_rows hp hp5 (by omega)
    · rw [pow_succ]; exact mul_dvd_mul hx dvd_rfl
    · rw [pow_succ]; exact mul_dvd_mul hz dvd_rfl
    · rw [pow_succ]; exact mul_dvd_mul hv dvd_rfl
    · rw [pow_succ]; exact mul_dvd_mul hN dvd_rfl

    · rw [he]; push_cast; ring

def Towers : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ u v r : ℕ, 1 ≤ r →
    (A (u*p^r) (v*p^r) ≡ A (u*p^(r-1)) (v*p^(r-1)) [ZMOD (p:ℤ)^(3*r)]) ∧
    (1 ≤ u → A (u*p^r-1) (v*p^r) ≡ A (u*p^(r-1)-1) (v*p^(r-1)) [ZMOD (p:ℤ)^(3*r)])

theorem towers : Towers := by
  intro p hp hp5 u v r hr
  obtain ⟨R,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  let U := u*p^R
  let D := v*p^R
  let H := U+D
  have hu : p^R∣U := dvd_mul_left _ _
  have hd : p^R∣D := dvd_mul_left _ _
  have hh : p^R∣H := dvd_add hu hd
  have hU : (p:ℤ)^R∣(U:ℤ) := by exact_mod_cast hu
  have hH : (p:ℤ)^R∣(H:ℤ) := by exact_mod_cast hh
  have ho := hp.odd_of_ne_two (by omega)
  have sign (k : ℕ) : (-1:ℤ)^(k*p)=(-1:ℤ)^k := by
    rw [Nat.mul_comm,pow_mul,ho.neg_one_pow]
  simp only [Nat.succ_sub_one,pow_succ p R,←Nat.mul_assoc]
  change (A (U*p) (D*p) ≡ A U D [ZMOD _]) ∧ (1≤u → A (U*p-1) (D*p) ≡ A (U-1) D [ZMOD _])
  have hsum : U*p+D*p=H*p := (Nat.add_mul ..).symm
  constructor
  · by_cases h : H=0
    · have hU0 : U=0 := by dsimp [H] at h; omega
      have hD0 : D=0 := by dsimp [H] at h; omega
      simp [hU0,hD0]
    rw [A_rows_pos (U*p),A_rows_pos U,hsum,sign]
    have step := weighted_row_sum_step hp hp5 (by exact_mod_cast h : (H:ℤ)≠0)
      hH hd (show (U:ℤ)=(H:ℤ)-D by dsimp [H]; ring) hU hh
    simpa only [Nat.cast_mul] using (Int.ModEq.refl ((-1:ℤ)^H)).mul step
  · intro hu0
    have hUpos : 0<U := Nat.mul_pos (by omega) (pow_pos hp.pos _)
    have hHp : 0<H := by dsimp [H]; omega
    have hHp' := Nat.mul_pos hHp hp.pos
    have sign' : (-1:ℤ)^(H*p-1)=(-1:ℤ)^(H-1) := by
      have h1 := congrArg (fun a : ℤ => a*(-1)) (sign H)
      conv at h1 => lhs; arg 1; rw [show H*p=H*p-1+1 by omega,pow_succ]
      conv at h1 => rhs; arg 1; rw [show H=H-1+1 by omega,pow_succ]
      simpa using h1
    rw [A_rows_neg _ _ (Nat.mul_pos hUpos hp.pos), A_rows_neg _ _ hUpos,hsum,sign']
    have step := weighted_row_sum_step hp hp5 (neg_ne_zero.mpr (by exact_mod_cast hUpos.ne'))
      (dvd_neg.mpr hU) hd (show -(H:ℤ)= -(U:ℤ)-D by dsimp [H]; ring)
      (dvd_neg.mpr hH) hh
    simpa only [Nat.cast_mul,←neg_mul] using (Int.ModEq.refl ((-1:ℤ)^(H-1))).mul step

#print axioms towers

theorem a363984 :
    ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
      (a (n*p^r-1) ≡ a (n*p^(r-1)-1) [ZMOD (p:ℤ)^(3*r)]) ∧
      (a (n*p^r) ≡ a (n*p^(r-1)) [ZMOD (p:ℤ)^(3*r)]) := by
  intro p hp hp5 n r hn hr
  obtain ⟨ha,hb⟩ := towers p hp hp5 n 0 r hr
  simpa [A_axis_a] using And.intro (hb hn) ha

theorem a363983 :
    ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
      (p:ℤ)^(3*r) ∣ OMA.S_oeis_a363983.a (n*p^r) - OMA.S_oeis_a363983.a (n*p^(r-1)) := by
  intro p hp hp5 n r _ hr
  have h := (towers p hp hp5 0 n r hr).1
  simpa [A_axis_b, b, OMA.S_oeis_a363983.a] using Int.modEq_iff_dvd.mp h.symm


#print axioms a363984
#print axioms a363983
#print axioms A_axis_a
#print axioms A_axis_b
#print axioms A_rows_pos
#print axioms A_rows_neg
end Familia
