import DLow
namespace OMA.S_oeis_a363984
open Finset Whipple OeisA363986Part23 A363983
noncomputable section

lemma nonzero_unit {p k : ℕ} (h : ¬p∣k) : 0 < k :=
  Nat.pos_of_ne_zero (fun e => h (e ▸ dvd_zero _))

lemma unit_inv {p k : ℕ} (hp : p.Prime) (h : ¬p∣k) :
    pDvdRat p 0 ((k:ℚ)⁻¹) :=
  pDvdRat_inv_nat (nonzero_unit h) (hp.coprime_iff_not_dvd.mpr h)

lemma frac_compare {p d j g : ℕ} (hp : p.Prime) (hj : ¬p∣j) (hg : ¬p∣g)
    (W sign : ℤ) (hs : (p:ℤ)^d∣(j:ℤ)-sign*g) :
    pDvdRat p d ((W:ℚ)/(j*g)-(sign*W:ℤ)/((j:ℚ)*j)) := by
  have hm := pDvdRat_mul (pDvdRat_of_int _ (dvd_mul_of_dvd_right hs W))
    (pDvdRat_mul (pDvdRat_mul (unit_inv hp hj) (unit_inv hp hj)) (unit_inv hp hg))
  simp only [Nat.add_zero] at hm
  convert hm using 1
  push_cast
  have := nonzero_unit hj
  have := nonzero_unit hg
  field_simp
  <;> ring

lemma block_side {q L a i j : ℕ} (ha : q∣a)
    (hi : Interior q L i) (hj : Interior q L j) : (a < i ↔ a < j) := by
  obtain ⟨c,rfl⟩ := ha
  obtain ⟨h1,h2⟩ := hi
  obtain ⟨h3,h4⟩ := hj
  rw [Nat.mul_comm q c]
  by_cases hc : c≤L
  · have := Nat.mul_le_mul_right q hc; omega
  · have := Nat.mul_le_mul_right q (show L+1≤c by omega); omega

lemma Interior.shiftDown {q L a i : ℕ} (hi : Interior q L i) (ha : q*a < i) :
    Interior q (L-a) (i-q*a) := by
  obtain ⟨lo,up⟩ := hi
  have h : a≤L := by
    by_contra! hc
    have := Nat.mul_le_mul_right q (show L+1≤a by omega); nlinarith
  have he := congrArg (fun n : ℕ => n*q) (Nat.sub_add_cancel h)
  simp only [Nat.add_mul,Nat.one_mul] at *
  rw [Nat.mul_comm q a] at ha ⊢
  constructor <;> (try simp only [Nat.add_mul,Nat.one_mul]) <;> omega

def active (rev : Bool) (b j : ℕ) : Prop := if rev then b < 2*j ∧ j < b else b < j
instance (rev : Bool) (b j : ℕ) : Decidable (active rev b j) := by unfold active; infer_instance

def moving (rev : Bool) (b j : ℕ) := if rev then b-j else b+j
def gap (rev : Bool) (b j : ℕ) := if rev then 2*j-b else j-b

def fiberWeight (rev : Bool) (z : ℤ) (b j : ℕ) : ℤ :=
  if active rev b j then P z j * P (-z) (moving rev b j-1) *
    P z (gap rev b j) * P z (gap rev b j-1) else 0

lemma fiber_variation {p d b : ℕ} {z : ℤ} (hp : p.Prime)
    (hz : (p:ℤ)^d∣z) (hb : p^d∣b) (rev : Bool)
    (t : ℕ) (ht : t≤d) (L i j : ℕ)
    (hi : Interior (p^t) L (2*i)) (hj : Interior (p^t) L (2*j)) :
    fiberWeight rev z b i ≡ fiberWeight rev z b j [ZMOD (p:ℤ)^(d-t+1)] := by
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
  · simp only [fiberWeight,if_pos h,if_pos (hs.mp h)]
    have hP := P_variation hp ht hz (by decide : 0≤1) ha hk
    cases rev with
    | false =>
      have h1 : b < i := h
      have h2 := side.mp h1
      rw [hc] at h1 h2
      have hm := P_variation hp ht (dvd_neg.mpr hz) (by decide : 1≤1) (ha.translate c) (hk.translate c)
      have hg := P_variation hp ht hz (by decide : 0≤1) (ha.shiftDown h1) (hk.shiftDown h2)
      have hf := P_variation hp ht hz (by decide : 1≤1) (ha.shiftDown h1) (hk.shiftDown h2)
      simpa only [moving,gap,Bool.false_eq_true,if_false,←hc,Nat.sub_zero,Nat.add_comm b] using
        (((hP.mul hm).mul hg).mul hf)
    | true =>
      have ⟨ha1,ha2⟩ : b<2*i ∧ i < b := h
      have ⟨hk1,hk2⟩ : b<2*j ∧ j < b := hs.mp h
      rw [hc] at ha1 ha2 hk1 hk2
      have hm := P_variation hp ht (dvd_neg.mpr hz) (by decide : 1≤1) (ha.reflect ha2) (hk.reflect hk2)
      have hg := P_variation hp ht hz (by decide : 0≤1) (hi.shiftDown ha1) (hj.shiftDown hk1)
      have hf := P_variation hp ht hz (by decide : 1≤1) (hi.shiftDown ha1) (hj.shiftDown hk1)
      simpa only [moving,gap,if_true,←hc,Nat.sub_zero] using (((hP.mul hm).mul hg).mul hf)
  · simp [fiberWeight,h,mt hs.mpr h]

def fiberTerm (rev : Bool) (z : ℤ) (b j : ℕ) : ℚ :=
  if active rev b j then lowTerm z j (if rev then b-j else b) else 0

lemma fiber_eq {p b j : ℕ} (hp : p.Prime) (hb : p∣b) (hj : ¬p∣j) (rev : Bool) (z : ℤ) :
    fiberTerm rev z b j = (-(z^2*E z b):ℤ) *
      ((fiberWeight rev z b j:ℚ)/(j*moving rev b j)) := by
  by_cases h : active rev b j
  · have jpos := nonzero_unit hj
    have extract (k : ℕ) (hk : 0<k) : ((E z k:ℤ):ℚ) =
        -(z:ℚ)*((P (-z) (k-1):ℤ):ℚ)/k := by
      apply (eq_div_iff (by exact_mod_cast hk.ne' : (k:ℚ)≠0)).mpr
      rw [mul_comm]
      exact_mod_cast E_mass_identity z hk
    cases rev with
    | false =>
      simp only [fiberTerm,fiberWeight,if_pos h,moving,gap,Bool.false_eq_true,if_false,
        lowTerm,Int.cast_mul,Int.cast_neg,Int.cast_pow]
      rw [extract (b+j) (by omega)]
      ring
    | true =>
      have ⟨h1,h2⟩ : b<2*j ∧ j < b := h
      simp only [fiberTerm,fiberWeight,if_pos h,moving,gap,if_true,
        lowTerm,Int.cast_mul,Int.cast_neg,Int.cast_pow,
        show b-j+j=b by omega, show j-(b-j)=2*j-b by omega]
      rw [extract (b-j) (by omega)]
      ring
  · simp [fiberTerm,fiberWeight,h]

lemma fiber_cancel {p r H b : ℕ} {z : ℤ} (hp : p.Prime) (hp5 : 5≤p)
    (hr : 1≤r) (hz : (p:ℤ)^r∣z) (hH : p^r∣H) (hb : p∣b) (rev : Bool) :
    pDvdRat p (3*r) (∑ j ∈ (range H).filter (fun j => ¬p∣j), fiberTerm rev z b j) := by
  letI : Fact p.Prime := ⟨hp⟩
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
  have hm : (p:ℤ)^(r-d)∣E z b := by
    by_cases e : b=0
    · simp [d,e]
    · simpa only [d,if_neg e,show r-min r (padicValNat p b)=r-padicValNat p b by omega] using E_mass hp (Nat.pos_of_ne_zero e) hz
  let W := fiberWeight rev z b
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
      · simp [W,fiberWeight,h,pDvdRat_zero]
    · have hc := frac_unit_cancel hp hp5 hd ((pow_dvd_pow p hdr).trans hH) (fun j => sign*W j) id
        (by intro j _ hu; exact ⟨hu,by simp⟩) (by
          intro t _ ht L i j _ _ hi hj
          exact (Int.ModEq.refl sign).mul (fiber_variation hp ((pow_dvd_pow _ hdr).trans hz) hbd rev t ht L i j hi hj))
      simpa using hc
  have hcoef := dvd_neg.mpr (mul_dvd_mul (mul_dvd_mul hz hz) hm)
  rw [←pow_add,←pow_add,←sq] at hcoef
  have h := pDvdRat_mul (pDvdRat_of_int _ hcoef) hfrac
  rw [show r+r+(r-d)+d=3*r by omega,mul_sum] at h
  convert h using 1
  apply sum_congr rfl
  intro j hj
  exact fiber_eq hp hb (mem_filter.mp hj).2 rev z

lemma both_units {p r j i : ℕ} {z : ℤ} (hp : p.Prime) (hz : (p:ℤ)^r∣z)
    (hj : ¬p∣j) (hi : ¬p∣i) (hf : ¬p∣i+j) :
    pDvdRat p (3*r) (lowTerm z j i) := by
  letI : Fact p.Prime := ⟨hp⟩
  have mass (k : ℕ) (hu : ¬p∣k) : (p:ℤ)^r∣E z k := by
    have h0 := nonzero_unit hu
    have hv : padicValNat p k = 0 := by
      have ht := mt (padicValNat_dvd_iff_le h0.ne').mpr (show ¬p^1∣k by simpa using hu)
      omega
    simpa [hv] using E_mass hp h0 hz
  have hm := mul_dvd_mul (mul_dvd_mul hz (mass i hi)) (mass _ hf)
  rw [←pow_add,←pow_add,show r+r+r=3*r by omega] at hm
  have h := pDvdRat_mul (pDvdRat_of_int _ (dvd_mul_of_dvd_left hm
    (P z j*P z (j-i)*P z (j-i-1)))) (unit_inv hp hj)
  rw [Nat.add_zero] at h
  convert h using 1
  simp only [lowTerm,Int.cast_mul,div_eq_mul_inv]
  ring

lemma rows_partition {p H j : ℕ} (z : ℤ) (hj : j<H) (hu : ¬p∣j) :
    (row z j:ℚ) =
      (∑ b ∈ (range (2*H)).filter (fun b => p∣b), fiberTerm false z b j) +
      (∑ b ∈ (range (2*H)).filter (fun b => p∣b), fiberTerm true z b j) +
      ∑ i ∈ ((range j).filter (fun i => ¬p∣i)).filter (fun i => ¬p∣i+j), lowTerm z j i := by
  classical
  rw [row_low (nonzero_unit hu),←sum_filter_add_sum_filter_not (range j) (fun i => p∣i),
    ←sum_filter_add_sum_filter_not ((range j).filter (fun i => ¬p∣i)) (fun i => p∣i+j),
    ←add_assoc]
  congr 2
  · trans ∑ i ∈ (range j).filter (fun i => p∣i), fiberTerm false z i j
    · apply sum_congr rfl
      intro i hi
      simp [fiberTerm,active,mem_range.mp (mem_filter.mp hi).1]
    · apply sum_subset
      · intro i hi
        obtain ⟨hr,hp⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hr; omega),hp⟩
      · intro i hi hn
        have h : ¬i<j := fun h => hn (mem_filter.mpr ⟨mem_range.mpr h,(mem_filter.mp hi).2⟩)
        simp [fiberTerm,active,h]
  · let S := (range (2*H)).filter (fun b => p∣b)
    trans ∑ b ∈ S.filter (fun b => active true b j), fiberTerm true z b j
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
        simp [fiberTerm,active,show i+j<2*j by omega,show j < i+j by omega]
    · apply sum_subset (filter_subset _ _)
      intro b hb hn
      have hh : ¬active true b j := fun h => hn (mem_filter.mpr ⟨hb,h⟩)
      simp [fiberTerm,hh]

lemma unit_rows {p r H : ℕ} {z : ℤ} (hp : p.Prime) (hp5 : 5≤p)
    (hr : 1≤r) (hz : (p:ℤ)^r∣z) (hH : p^r∣H) :
    (p:ℤ)^(3*r)∣ ∑ j ∈ (range H).filter (fun j => ¬p∣j), row z j := by
  apply int_dvd_of_pDvdRat
  rw [Int.cast_sum]
  let J := (range H).filter (fun j => ¬p∣j)
  let B := (range (2*H)).filter (fun b => p∣b)
  have hc (rev : Bool) : pDvdRat p (3*r) (∑ j ∈ J, ∑ b ∈ B, fiberTerm rev z b j) := by
    rw [sum_comm]
    apply pDvdRat_sum
    intro b hb
    exact fiber_cancel hp hp5 hr hz hH (mem_filter.mp hb).2 rev
  rw [sum_congr rfl (fun j hj => rows_partition z (mem_range.mp (mem_filter.mp hj).1) (mem_filter.mp hj).2)]
  simp only [sum_add_distrib]
  apply pDvdRat_add (pDvdRat_add (hc false) (hc true))
  apply pDvdRat_sum
  intro j hj
  apply pDvdRat_sum
  intro i hi
  exact both_units hp hz (mem_filter.mp hj).2 (mem_filter.mp (mem_filter.mp hi).1).2 (mem_filter.mp hi).2

end
end OMA.S_oeis_a363984
