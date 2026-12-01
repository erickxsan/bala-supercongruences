import Arithmetic
import Local

namespace OMA.S_oeis_a363984
open OeisA363986Part23 Whipple

def Rel (p e : ℕ) (big small : ℚ) : Prop :=
  ∃ q : ℚ, pDvdRat p e q ∧ big = small * (1 + q)

lemma Rel.refl (p e : ℕ) (a : ℚ) : Rel p e a a := ⟨0, pDvdRat_zero .., by ring⟩

lemma Rel.smul {p e : ℕ} {a b : ℚ} (h : Rel p e a b) (c : ℚ) :
    Rel p e (c*a) (c*b) := by
  obtain ⟨q,hq,rfl⟩ := h
  exact ⟨q,hq,by ring⟩

lemma Rel.mul {p e : ℕ} {a b c d : ℚ} (h : Rel p e a b) (g : Rel p e c d) :
    Rel p e (a*c) (b*d) := by
  obtain ⟨q,hq,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  exact ⟨q+v+q*v, pDvdRat_add (pDvdRat_add hq hv)
    (pDvdRat_mono (by omega) (pDvdRat_mul hq hv)), by ring⟩

lemma Rel.diff {p e v : ℕ} {a b : ℚ} (h : Rel p e a b) (hb : pDvdRat p v b) :
    pDvdRat p (v+e) (a-b) := by
  obtain ⟨q,hq,rfl⟩ := h
  convert pDvdRat_mul hb hq using 1 <;> ring

lemma choose_rel {p n k A B : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : p^B ∣ n) (hk : p^B ∣ k) (h : p^A ∣ n ∨ p^A ∣ k ∨ p^A ∣ n-k) :
    Rel p (3+A+2*B) (((n*p).choose (k*p) : ℕ) : ℚ) (n.choose k : ℚ) := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hk0 : k=0
  · subst k; simpa using Rel.refl p (3+A+2*B) 1
  by_cases heq : k=n
  · subst k; simpa using Rel.refl p (3+A+2*B) 1
  by_cases hlt : n<k
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (Nat.mul_lt_mul_of_pos_right hlt hp.pos)]
    exact Rel.refl .. 
  have hD : 0 < n-k := by omega
  have hn0 : n ≠ 0 := by omega
  have hval : 3+A+2*B ≤ 3+padicValNat p k+padicValNat p (n-k)+padicValNat p n := by
    have := (padicValNat_dvd_iff_le hn0).mp hn
    have := (padicValNat_dvd_iff_le hk0).mp hk
    have := (padicValNat_dvd_iff_le hD.ne').mp (Nat.dvd_sub hn hk)
    rcases h with h|h|h
    · have := (padicValNat_dvd_iff_le hn0).mp h; omega
    · have := (padicValNat_dvd_iff_le hk0).mp h; omega
    · have := (padicValNat_dvd_iff_le hD.ne').mp h; omega
  have hd := kazandzidis_pow hp hp5 k (n-k) (by omega) hD
  rw [show k+(n-k)=n by omega] at hd
  let d := n.choose k
  have hd0 : 0 < d := Nat.choose_pos (by omega)
  let z : ℤ := ((n*p).choose (k*p):ℤ) - d
  let e := 3+A+2*B
  have hm : (p:ℤ)^(e+padicValNat p d) ∣ z :=
    (pow_dvd_pow _ (Nat.add_le_add_right hval _)).trans hd
  refine ⟨(z:ℚ)/d, ?_, ?_⟩
  · have hh := pDvdRat_div_nat hp hd0 (le_refl (padicValNat p d))
        (Nat.le_add_left (padicValNat p d) e) (pDvdRat_of_int z hm)
    simpa [e] using hh
  · change _ = (d:ℚ)*(1+(z:ℚ)/d)
    have hdq : (d:ℚ) ≠ 0 := by positivity
    simp only [z, Int.cast_sub, Int.cast_natCast]
    field_simp
    ring

lemma neg_choose_clear (n k : ℕ) (hn : 0<n) :
    ((n+k:ℕ):ℤ) * Ring.choose (-(n:ℤ)) k =
    (-1:ℤ)^k * n * ((n+k).choose k : ℤ) := by
  rw [Ring.choose_neg]
  have h := Nat.choose_mul_succ_eq (n+k-1) k
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n+k), show n+k-k=n by omega] at h
  rw [show (n:ℤ)+k-1 = ↑(n+k-1:ℕ) by omega, Ring.choose_natCast]
  change _ * (((Int.negOnePow k : ℤˣ):ℤ) * _) = _
  rw [Int.coe_negOnePow_natCast]
  have h' := congrArg (fun a : ℕ => (a:ℤ)) h
  push_cast at h' ⊢
  linear_combination ((-1:ℤ)^k)*h'

lemma neg_choose_rat (n k : ℕ) (hn : 0<n) :
    ((Ring.choose (-(n:ℤ)) k : ℤ):ℚ) =
    ((-1:ℚ)^k * n / (n+k)) * ((n+k).choose k : ℚ) := by
  have h := congrArg (fun a : ℤ => (a:ℚ)) (neg_choose_clear n k hn)
  push_cast at h
  field_simp
  linarith

lemma choose_signed_rel {p k A B : ℕ} (z : ℤ) (hp : p.Prime) (hp5 : 5≤p)
    (hz : (p:ℤ)^B ∣ z) (hk : p^B ∣ k)
    (hh : (p:ℤ)^A ∣ z ∨ (p:ℤ)^A ∣ (k:ℤ) ∨ (p:ℤ)^A ∣ z-k) :
    Rel p (3+A+2*B) ((Ring.choose (z*p) (k*p):ℤ):ℚ) ((Ring.choose z k:ℤ):ℚ) := by
  by_cases hpos : 0 ≤ z
  · lift z to ℕ using hpos with n
    simp only [← Nat.cast_mul, Ring.choose_natCast, Int.cast_natCast]
    apply choose_rel hp hp5 (by exact_mod_cast hz) hk
    rcases hh with h|h|h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (Or.inl (by exact_mod_cast h))
    · apply Or.inr; apply Or.inr
      by_cases hn : k ≤ n
      · exact_mod_cast (show (p:ℤ)^A ∣ ((n-k:ℕ):ℤ) by simpa [Nat.cast_sub hn] using h)
      · simp [Nat.sub_eq_zero_of_le (by omega : n≤k)]
  · let n := z.natAbs
    have hnz : z = -(n:ℤ) := by dsimp [n]; omega
    have hn : 0 < n := by omega
    rw [hnz] at hz hh ⊢
    have hnB : p^B ∣ n := by
      exact_mod_cast (show (p:ℤ)^B ∣ (n:ℤ) from dvd_neg.mp hz)
    have hv : p^A ∣ n+k ∨ p^A ∣ k ∨ p^A ∣ n+k-k := by
      rcases hh with h|h|h
      · right; right; rw [Nat.add_sub_cancel]; exact_mod_cast (show (p:ℤ)^A ∣ (n:ℤ) from dvd_neg.mp h)
      · right; left; exact_mod_cast h
      · left
        exact_mod_cast (dvd_neg.mp (show (p:ℤ)^A ∣ -((n:ℤ)+k) by convert h using 1 <;> ring))
    have sc := choose_rel hp hp5 (dvd_add hnB hk) hk hv
    rw [show -(n:ℤ)*(p:ℤ) = -((n*p:ℕ):ℤ) by push_cast; ring,
      neg_choose_rat _ _ (Nat.mul_pos hn hp.pos), neg_choose_rat _ _ hn]
    rw [show n*p+k*p=(n+k)*p by ring]
    have hs : (-1:ℚ)^(k*p)=(-1:ℚ)^k := by
      rw [Nat.mul_comm, pow_mul, (hp.odd_of_ne_two (by omega)).neg_one_pow]
    rw [hs]
    convert sc.smul ((-1:ℚ)^k * n / (n+k)) using 2
    push_cast
    field_simp

section
variable {p k A B : ℕ} {z : ℤ}
variable (hp : p.Prime) (hp5 : 5≤p) (hz : (p:ℤ)^B ∣ z) (hk : p^B ∣ k)
variable (hh : (p:ℤ)^A ∣ z ∨ (p:ℤ)^A ∣ (k:ℤ))

include hp hp5 hz hk hh in
lemma E_rel : Rel p (3+A+2*B) ((E (z*p) (k*p):ℤ):ℚ) ((E z k:ℤ):ℚ) := by
  have hc := choose_signed_rel z hp hp5 hz hk (hh.imp_right Or.inl)
  simp only [E, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [Nat.mul_comm k p, pow_mul, (hp.odd_of_ne_two (by omega)).neg_one_pow, Nat.mul_comm p k]
  exact hc.smul _

include hp hp5 hz hk hh in
lemma P_rel : Rel p (3+A+2*B) ((P (z*p) (k*p):ℤ):ℚ) ((P z k:ℤ):ℚ) := by
  have hk' : (p:ℤ)^B ∣ (k:ℤ) := by exact_mod_cast hk
  unfold P
  rw [Nat.cast_mul, ← add_mul]
  apply choose_signed_rel _ hp hp5 (dvd_add hz hk') hk
  rcases hh with h|h
  · right; right; simpa using h
  · exact Or.inr (Or.inl h)

include hp hp5 hz hk hh in
lemma P_prev_rel (hzn : z ≠ 0) (hk0 : 0<k) :
    Rel p (3+A+2*B) ((P (z*p) (k*p-1):ℤ):ℚ) ((P z (k-1):ℤ):ℚ) := by
  have rel := E_rel hp hp5 (dvd_neg.mpr hz) hk (hh.imp_left dvd_neg.mpr)
  have id (x : ℤ) (i : ℕ) (hx : x ≠ 0) (hi : 0 < i) :
      ((P x (i-1):ℤ):ℚ) = (i / (x:ℚ)) * ((E (-x) i : ℤ) : ℚ) := by
    have h := congrArg (fun a : ℤ => (a:ℚ)) (E_mass_identity (-x) hi)
    simp only [neg_neg, Int.cast_mul, Int.cast_natCast] at h
    field_simp
    linarith
  rw [id _ _ (mul_ne_zero hzn (by exact_mod_cast hp.ne_zero)) (Nat.mul_pos hk0 hp.pos),
    id _ _ hzn hk0, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← neg_mul]
  have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simpa [mul_div_mul_right _ _ hpq] using rel.smul ((k:ℚ)/z)
end

#print axioms P_prev_rel
#print axioms choose_signed_rel
#print axioms choose_rel
end OMA.S_oeis_a363984
