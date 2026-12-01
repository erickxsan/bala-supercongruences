import Rows
import Scale
import Variation
namespace OMA.S_oeis_a363984
open Finset Whipple OeisA363986Part23 A363983
noncomputable section

lemma rat_sum_sub {p e : ℕ} {s : Finset ℕ} {f g : ℕ → ℚ}
    (hf : ∀ k ∈ s, pDvdRat p e (f k-g k)) (hg : pDvdRat p e (∑ k ∈ s,g k)) :
    pDvdRat p e (∑ k ∈ s, f k) := by
  have h := pDvdRat_sum hf
  rw [sum_sub_distrib] at h
  simpa using pDvdRat_add h hg

lemma frac_unit_cancel {p d N : ℕ} (hp : p.Prime) (hp5 : 5≤p) (hd : 1≤d)
    (hN : p^d∣N) (W : ℕ → ℤ) (g : ℕ → ℕ)
    (hg : ∀ k ∈ range N, ¬p∣k → ¬p∣g k ∧ (p:ℤ)^d∣(g k:ℤ)-k)
    (hv : ∀ t, 1≤t → t≤d → ∀ L i j, i<N → j<N →
      Interior (p^t) L (2*i) → Interior (p^t) L (2*j) →
      W i ≡ W j [ZMOD (p:ℤ)^(d-t+1)]) :
    pDvdRat p d (∑ k ∈ (range N).filter (fun k => ¬p∣k), (W k:ℚ)/(k*g k)) := by
  apply rat_sum_sub (g:=fun k => ((W k * (inverseLift p d k)^2:ℤ):ℚ))
  · intro k hk
    obtain ⟨hr,hu⟩ := mem_filter.mp hk
    obtain ⟨hgu,hgdiff⟩ := hg k hr hu
    let l := inverseLift p d k
    have hl : (p:ℤ)^d ∣ (k:ℤ)*l-1 := inverseLift_spec hp hu
    have hl' : (p:ℤ)^d ∣ (g k:ℤ)*l-1 := by
      rw [show (g k:ℤ)*l-1 = ((g k:ℤ)-k)*l+((k:ℤ)*l-1) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hgdiff l) hl
    have hh : (p:ℤ)^d ∣ W k*(1-(k:ℤ)*g k*l^2) := by
      apply dvd_mul_of_dvd_right
      convert dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left hl ((g k:ℤ)*l)) hl') using 1 <;> ring
    have hi k' (h : ¬p∣k') : pDvdRat p 0 ((k':ℚ)⁻¹) :=
      pDvdRat_inv_nat (Nat.pos_of_ne_zero (fun he => h (he ▸ dvd_zero _))) (hp.coprime_iff_not_dvd.mpr h)
    have denom := pDvdRat_mul (hi k hu) (hi (g k) hgu)
    have prod := pDvdRat_mul (pDvdRat_of_int _ hh) denom
    simp only [Nat.add_zero] at prod
    convert prod using 1
    have hk0 : k ≠ 0 := fun e => hu (e ▸ dvd_zero _)
    have hg0 : g k ≠ 0 := fun e => hgu (e ▸ dvd_zero _)
    push_cast
    dsimp [l]
    field_simp
  · simpa only [Int.cast_sum] using pDvdRat_of_int _ (prefix_cancel hp hp5 hd hN W hv)

def highTerm (z : ℤ) (j k : ℕ) : ℤ :=
  E z k * P z k * (k.choose j:ℤ) * E (-(k:ℤ)) j * E ((2*j:ℕ):ℤ) k

lemma high_scaled {p R j k : ℕ} {z : ℤ} (hp : p.Prime) (hp5 : 5≤p)
    (hz : (p:ℤ)^R∣z) (hj : p^R∣j) (hk0 : 0<k) :
    (p:ℤ)^(3*(R+1)) ∣ highTerm (z*p) (j*p) (k*p)-highTerm z j k := by
  letI : Fact p.Prime := ⟨hp⟩
  let u := min R (padicValNat p k)
  have hu : u≤R := min_le_left .. 
  have hk : p^u∣k := (padicValNat_dvd_iff_le hk0.ne').mpr (min_le_right ..)
  have hj' := (pow_dvd_pow p hu).trans hj
  have hz' := (pow_dvd_pow (p:ℤ) hu).trans hz
  have h2 : (p:ℤ)^R∣((2*j:ℕ):ℤ) := by exact_mod_cast dvd_mul_of_dvd_right hj 2
  have h1 := E_rel hp hp5 hz' hk (Or.inl hz)
  have h3 := P_rel hp hp5 hz' hk (Or.inl hz)
  have h4 := choose_rel hp hp5 hk hj' (Or.inr (Or.inl hj))
  have hk' : (p:ℤ)^u∣-(k:ℤ) := dvd_neg.mpr (by exact_mod_cast hk)
  have h5 := E_rel hp hp5 hk' hj' (Or.inr (by exact_mod_cast hj : (p:ℤ)^R∣(j:ℤ)))
  have h6 := E_rel hp hp5 ((pow_dvd_pow _ hu).trans h2) hk (Or.inl h2)
  have hrel := (((h1.mul h3).mul h4).mul h5).mul h6
  have hs : R-padicValNat p k = R-u := by dsimp [u]; omega
  have em (y : ℤ) (hy : (p:ℤ)^R∣y) : (p:ℤ)^(R-u)∣E y k := by
    simpa only [hs] using E_mass hp hk0 hy
  have hm := mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (em z hz) (P z k)) (k.choose j:ℤ)) (E (-(k:ℤ)) j))
      (em _ h2)
  rw [← pow_add] at hm
  have he : 3*(R+1) = ((R-u)+(R-u))+(3+R+2*u) := by omega
  rw [he]
  apply int_dvd_of_pDvdRat
  have ht : Rel p (3+R+2*u) ((highTerm (z*p) (j*p) (k*p):ℤ):ℚ) ((highTerm z j k:ℤ):ℚ) := by
    simpa only [highTerm,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,neg_mul,
      ← Nat.mul_assoc] using hrel
  simpa only [Int.cast_sub] using ht.diff (pDvdRat_of_int _ hm)

lemma E_neg_nat (n k : ℕ) (h : 0<n+k) :
    E (-(n:ℤ)) k = ((n+k-1).choose k:ℤ) := by
  rw [E, Ring.choose_neg, show (n:ℤ)+k-1 = ↑(n+k-1:ℕ) by omega, Ring.choose_natCast]
  change _ * (((Int.negOnePow k:ℤˣ):ℤ) * _) = _
  rw [Int.coe_negOnePow_natCast]
  rcases neg_one_pow_eq_or (R:=ℤ) k with hh|hh <;> simp [hh]

lemma row_high (z : ℤ) {j : ℕ} (hj : 0<j) :
    row z j = (-1)^j * ∑ k ∈ range (2*j+1), highTerm z j k := by
  rw [row]
  congr 1
  trans ∑ k ∈ Icc j (2*j), highTerm z j k
  · apply sum_congr rfl
    intro k hk
    rw [highTerm, E_neg_nat _ _ (by omega), E, E, Ring.choose_natCast]
    push_cast
    rcases neg_one_pow_eq_or (R:=ℤ) k with h|h <;> rw [h] <;> ring
  · apply sum_subset
    · intro k hk; simp only [mem_Icc,mem_range] at *; omega
    · intro k hk hn
      simp only [mem_range, mem_Icc] at *
      simp [highTerm, Nat.choose_eq_zero_of_lt (by omega : k<j)]

lemma Interior.translate {q L i : ℕ} (hi : Interior q L i) (c : ℕ) :
    Interior q (L+c) (i+q*c) := by
  obtain ⟨lo,up⟩ := hi
  constructor <;> nlinarith

def highWeight (z : ℤ) (j k : ℕ) : ℤ :=
  P (-z) (k-1) * P (-((2*j:ℕ):ℤ)) (k-1) * P z k *
  (k.choose j:ℤ) * ((k+j-1).choose j:ℤ)

lemma high_units {p r j : ℕ} {z : ℤ} (hp : p.Prime) (hp5 : 5≤p) (hr : 1≤r)
    (hz : (p:ℤ)^r∣z) (hj : p^r∣j) (hj0 : 0<j) :
    (p:ℤ)^(3*r) ∣ ∑ k ∈ (range (2*j)).filter (fun k => ¬p∣k), highTerm z j k := by
  have h2 := dvd_mul_of_dvd_right hj 2
  have h2z : (p:ℤ)^r∣((2*j:ℕ):ℤ) := by exact_mod_cast h2
  have hfrac := frac_unit_cancel hp hp5 hr h2 (highWeight z j) id
    (by intro k _ h; exact ⟨h,by simp⟩) (by
      intro t ht htr L i k _ _ hi hk
      obtain ⟨il,iu⟩ := half_to_block hi.1 hi.2
      obtain ⟨kl,ku⟩ := half_to_block hk.1 hk.2
      have hI : Interior (p^t) (L/2) i := ⟨il,iu⟩
      have hK : Interior (p^t) (L/2) k := ⟨kl,ku⟩
      obtain ⟨c,hc⟩ := (pow_dvd_pow p htr).trans hj
      have hA := P_variation hp htr (dvd_neg.mpr hz) (by decide : 1≤1) hI hK
      have hB := P_variation hp htr (dvd_neg.mpr h2z) (by decide : 1≤1) hI hK
      have hC := P_variation hp htr hz (by decide : 0≤1) hI hK
      have hD := choose_variation hp htr hj (by decide : 0≤1) hI hK
      have hE := choose_variation hp htr hj (by decide : 1≤1) (hI.translate c) (hK.translate c)
      simpa only [highWeight,← hc,Nat.sub_zero] using ((((hA.mul hB).mul hC).mul hD).mul hE))
  have hc := mul_dvd_mul hz h2z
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
  have h1 := E_mass_identity z hk0
  have h2' := E_mass_identity ((2*j:ℕ):ℤ) hk0
  have eqn : (k:ℤ)^2 * highTerm z j k = (z*((2*j:ℕ):ℤ)) * highWeight z j k := by
    rw [highTerm, highWeight, E_neg_nat _ _ (by omega)]
    linear_combination (k*P z k*(k.choose j:ℤ)*((k+j-1).choose j:ℤ)*E ((2*j:ℕ):ℤ) k)*h1 -
      z*P (-z) (k-1)*P z k*(k.choose j:ℤ)*((k+j-1).choose j:ℤ)*h2'
  have hq := congrArg (fun v : ℤ => (v:ℚ)) eqn
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast] at hq ⊢
  simp only [id_eq]
  field_simp
  linear_combination hq

lemma multiples_sum {M : Type*} [AddCommMonoid M] (p N a : ℕ) (hp : 0<p) (ha : a≤1) (f : ℕ → M) :
    ∑ i ∈ (range (N*p+a)).filter (fun i => p∣i), f i = ∑ k ∈ range (N+a), f (k*p) := by
  symm
  apply sum_nbij' (fun k => k*p) (fun i => i/p)
  · intro k hk
    simp only [mem_range,mem_filter] at *
    refine ⟨?_,dvd_mul_left p k⟩
    by_cases h : k<N
    · have := Nat.mul_lt_mul_of_pos_right h hp; omega
    · have hh : k=N := by omega
      subst k
      omega
  · intro i hi
    obtain ⟨hi,⟨k,hk⟩⟩ := mem_filter.mp hi
    rw [hk,Nat.mul_div_cancel_left _ hp]
    simp only [mem_range] at *
    rw [hk, Nat.mul_comm p k] at hi
    by_contra! he
    by_cases ha0 : a=0
    · subst a; simp only [Nat.add_zero] at *; exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right p he)) hi
    · have := Nat.mul_le_mul_right p (show N+1≤k by omega)
      rw [Nat.add_mul,one_mul] at this; omega
  · intro k _; exact Nat.mul_div_cancel _ hp
  · intro i hi; exact Nat.div_mul_cancel (mem_filter.mp hi).2
  · intro k _; rfl

lemma D_high {p R j : ℕ} {z : ℤ} (hp : p.Prime) (hp5 : 5≤p)
    (hz : (p:ℤ)^R∣z) (hj : p^R∣j) (hj0 : 0<j) :
    (p:ℤ)^(3*(R+1)) ∣ row (z*p) (j*p)-row z j := by
  have hjp := Nat.mul_pos hj0 hp.pos
  have hs : (-1:ℤ)^(j*p)=(-1:ℤ)^j := by
    rw [Nat.mul_comm, pow_mul, (hp.odd_of_ne_two (by omega)).neg_one_pow]
  rw [row_high _ hjp,row_high _ hj0, hs,← mul_sub]
  apply dvd_mul_of_dvd_right
  let f := highTerm (z*p) (j*p)
  let g := highTerm z j
  change _ ∣ ∑ k ∈ range (2*(j*p)+1), f k - ∑ k ∈ range (2*j+1), g k
  rw [←Nat.mul_assoc 2 j p, ← sum_filter_add_sum_filter_not _ (fun k => p∣k), multiples_sum _ _ _ hp.pos (by decide)]
  have huv : (p:ℤ)^(3*(R+1)) ∣ ∑ k ∈ (range (2*j*p+1)).filter (fun i => ¬p∣i), f k := by
    rw [sum_filter, sum_range_succ,if_neg (not_not_intro (dvd_mul_left p (2*j))),add_zero,←sum_filter,Nat.mul_assoc]
    apply high_units hp hp5 (by omega) _ _ hjp
    · rw [pow_succ]; exact mul_dvd_mul hz dvd_rfl
    · rw [pow_succ]; exact mul_dvd_mul hj dvd_rfl
  rw [add_sub_right_comm,←sum_sub_distrib]
  apply dvd_add _ huv
  apply Finset.dvd_sum
  intro k _
  by_cases h : k=0
  · subst k
    simp [f,g, highTerm, Nat.choose_eq_zero_of_lt hj0, Nat.choose_eq_zero_of_lt hjp]
  · exact high_scaled hp hp5 hz hj (Nat.pos_of_ne_zero h)

def lowTerm (z : ℤ) (j i : ℕ) : ℚ :=
  ((z:ℚ)/j) * ((P z j * E z i * E z (i+j) * P z (j-i) * P z (j-i-1):ℤ):ℚ)

lemma row_low {j : ℕ} (hj : 0<j) (z : ℤ) :
    (row z j:ℚ) = ∑ i ∈ range j, lowTerm z j i := by
  have h := congrArg (fun a : ℤ => (a:ℚ)) (row_whipple z j hj)
  simp only [rhs,Int.cast_mul,Int.cast_natCast,Int.cast_sum] at h
  simp only [lowTerm, Int.cast_mul] 
  apply (mul_left_cancel₀ (by exact_mod_cast hj.ne' : (j:ℚ) ≠ 0))
  rw [h, mul_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  field_simp
  <;> ring

lemma low_scaled {p R j i : ℕ} {z : ℤ} (hp : p.Prime) (hp5 : 5≤p) (hz0 : z≠0)
    (hz : (p:ℤ)^R∣z) (hj0 : 0<j) (hi : i<j) (hs : padicValNat p j≤R) :
    pDvdRat p (3*(R+1)) (lowTerm (z*p) (j*p) (i*p)-lowTerm z j i) := by
  letI : Fact p.Prime := ⟨hp⟩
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
  have hP := P_rel hp hp5 hzu hju (Or.inl hz)
  have hE := E_rel hp hp5 hzu hiu (Or.inl hz)
  have hF := E_rel hp hp5 hzu (dvd_add hiu hju) (Or.inl hz)
  have hG := P_rel hp hp5 hzu (Nat.dvd_sub hju hiu) (Or.inl hz)
  have hH := P_prev_rel hp hp5 hzu (Nat.dvd_sub hju hiu) (Or.inl hz) hz0 (by omega)
  let b := P z j * E z i * E z (i+j) * P z (j-i) * P z (j-i-1)
  let v := if u=s then R-s else 2*(R-u)
  have em (k : ℕ) (h : ¬p^(u+1)∣k) : (p:ℤ)^(R-u)∣E z k := by
    have hk : k ≠ 0 := fun e => h (e ▸ dvd_zero _)
    have hh := mt (padicValNat_dvd_iff_le hk).mpr h
    exact (pow_dvd_pow _ (by omega : R-u ≤ R-padicValNat p k)).trans (E_mass hp (by omega) hz)
  have hnv : ¬p^(s+1) ∣ j := fun h => by have := (padicValNat_dvd_iff_le hj0.ne').mp h; dsimp [s] at this; omega
  have mass : (p:ℤ)^v ∣ E z i * E z (i+j) := by
    by_cases he : u=s
    · simp only [v,if_pos he,←he]
      by_cases hn : p^(u+1)∣i
      · have hnot : ¬p^(u+1)∣i+j := fun hd => hnv (by rw [←he]; simpa using Nat.dvd_sub hd hn)
        exact dvd_mul_of_dvd_right (em _ hnot) _
      · exact dvd_mul_of_dvd_left (em _ hn) _
    · have hia : i ≠ 0 := by intro h; simp [u,h] at he
      have hval : u=padicValNat p i := by dsimp [u] at *; simp only [if_neg hia] at *; omega
      have hn : ¬p^(u+1)∣i := fun hd => by have := (padicValNat_dvd_iff_le hia).mp hd; omega
      have hdj := (pow_dvd_pow p (by omega : u+1≤ s)).trans hj
      have hn' : ¬p^(u+1)∣i+j := fun hd => hn (by simpa using Nat.dvd_sub hd hdj)
      have hh := mul_dvd_mul (em _ hn) (em _ hn')
      simpa only [v,if_neg he,two_mul, pow_add] using hh
  have hb : (p:ℤ)^v∣b := by
    dsimp [b]; rw [mul_assoc (P z j) (E z i)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right mass _) _) _
  have hr := ((((hP.mul hE).mul hF).mul hG).mul hH)
  let big := P (z*p) (j*p) * E (z*p) (i*p) * E (z*p) ((i+j)*p) *
    P (z*p) ((j-i)*p) * P (z*p) ((j-i)*p-1)
  have hrel : Rel p (3+R+2*u) (big:ℚ) (b:ℚ) := by simpa only [b,big,Int.cast_mul] using hr
  have pref := pDvdRat_div_nat hp hj0 (le_refl s) hR (pDvdRat_of_int _ hz)
  have hd := pDvdRat_mul pref (hrel.diff (pDvdRat_of_int _ hb))
  apply pDvdRat_mono (M2:=(R-s)+(v+(3+R+2*u))) (by dsimp [v]; split <;> omega)
  convert hd using 1
  simp only [lowTerm, ← Nat.add_mul, ← Nat.sub_mul, Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
  rw [mul_div_mul_right _ _ (by exact_mod_cast hp.ne_zero : (p:ℚ)≠0)]
  dsimp only [b,big]
  push_cast
  ring

#print axioms low_scaled

#print axioms D_high

#print axioms high_units
#print axioms high_scaled
end
end OMA.S_oeis_a363984
