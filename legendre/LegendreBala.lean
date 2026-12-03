import LegendreSeries
import LegendreDifference
import LegendreThree

namespace LegendrePowers
open Series

private theorem v_signed {p : ℕ} (e : ℤ) (he : e=1 ∨ e= -1) (n : ℕ) :
    padicValInt p (e*n) = padicValNat p n := by
  rcases he with rfl|rfl <;> simp [padicValInt]

private theorem odd_sign {e : ℤ} (he : e=1 ∨ e= -1) {n : ℕ} (hn : Odd n) :
    e^n = e := by rcases he with rfl|rfl <;> simp [hn.neg_one_pow]

private theorem even_sign {e : ℤ} (he : e=1 ∨ e= -1) {n : ℕ} (hn : Even n) :
    e^n = 1 := by rcases he with rfl|rfl <;> simp [hn.neg_one_pow]

variable {p : ℕ} [hp : Fact p.Prime]

theorem bala_unshifted (hp5 : 5 ≤ p) (k : ℕ) (e : ℤ) (he : e=1 ∨ e= -1) :
    let q := p^(k+1)
    let d := q-p^k
    sequence e 0 q ≡ 2*(q:ℤ)+e [ZMOD (p:ℤ)^(k+4)] ∧
    sequence e 0 d ≡ 1 [ZMOD (p:ℤ)^(k+3)] := by
  let q := p^(k+1)
  let d := (p-1)*p^k
  have hd : q-p^k = d := by
    dsimp [q,d]
    rw [pow_succ', Nat.sub_mul,one_mul]
  have ho := hp.out.odd_of_ne_two (by omega)
  have evenD : Even d := by
    apply Even.mul_right
    obtain ⟨a,ha⟩ := ho
    exact ⟨a,by omega⟩
  have hpd : ¬p∣p-1 := fun h => (show p-1<p by omega).not_ge (Nat.le_of_dvd (by omega) h)
  have vd : padicValNat p d = k := by
    rw [show d = (p-1)*p^k from rfl, padicValNat.mul (by omega) (pow_ne_zero _ hp.out.ne_zero),
      padicValNat.eq_zero_of_not_dvd hpd,padicValNat.prime_pow,zero_add]
  have h1 := power_exponent hp5 k (e*q)
  have h2 := difference_exponent hp5 k (e*d)
  rw [v_signed e he, padicValNat.prime_pow] at h1
  rw [v_signed e he,vd] at h2
  change sequence e 0 q ≡ _ [ZMOD _] ∧ sequence e 0 (q-p^k) ≡ _ [ZMOD _]
  rw [hd,sequence_eq,sequence_eq,odd_sign he (ho.pow (n:=k+1)),even_sign he evenD]
  simp only [Nat.add_zero]
  constructor
  · have hh := (Int.modEq_iff_dvd.mpr h1).symm.mul_left e
    convert hh using 1 <;> first | omega | (rcases he with rfl|rfl <;> ring)
  · simpa [one_mul, Nat.add_comm] using (Int.modEq_iff_dvd.mpr h2).symm

private theorem shift_sequence {p : ℕ} [Fact p.Prime] (hp3 : 3≤p) (k : ℕ) (e : ℤ)
    (he : e=1 ∨ e= -1) (hh : (p:ℤ)^(3+padicValInt p (e*(p^(k+1):ℕ))) ∣
        B (p^(k+1)-1) (e*(p^(k+1):ℕ)) - 1) :
    sequence e 1 (p^(k+1)-1) ≡ 1 [ZMOD (p:ℤ)^(k+4)] := by
  let q := p^(k+1)
  have hq : 0<q := pow_pos (Fact.out : Nat.Prime p).pos _
  have ho := ((Fact.out : Nat.Prime p).odd_of_ne_two (by omega)).pow (n:=k+1)
  have hev : Even (q-1) := by obtain ⟨a,ha⟩ := ho; exact ⟨a,by change p^(k+1)-1=_; omega⟩
  rw [sequence_eq,even_sign he hev,one_mul,Nat.sub_add_cancel hq]
  rw [v_signed e he, padicValNat.prime_pow, show 3+(k+1)=k+4 by omega] at hh
  exact (Int.modEq_iff_dvd.mpr hh).symm

theorem bala_shifted (hp5 : 5 ≤ p) (k : ℕ) (e : ℤ) (he : e=1 ∨ e= -1) :
    let q := p^(k+1)
    sequence e 1 q ≡ 2*(q:ℤ)+2+e [ZMOD (p:ℤ)^3] ∧
    sequence e 1 (q-1) ≡ 1 [ZMOD (p:ℤ)^(k+4)] := by
  let q := p^(k+1)
  have ho := (hp.out.odd_of_ne_two (by omega)).pow (n:=k+1)
  constructor
  · rw [sequence_eq,odd_sign he ho]
    have hh := (Int.modEq_iff_dvd.mpr (power_exponent hp5 k (e*(q+1:ℕ)))).symm
    have hm := (hh.of_dvd (pow_dvd_pow (p:ℤ) (by omega : 3 ≤ 3+padicValInt p (e*(q+1:ℕ))))).mul_left e
    dsimp [q] at hm
    convert hm using 1 <;> rcases he with rfl|rfl <;> push_cast <;> ring
  · exact shift_sequence (by omega) k e he (shift_exponent hp5 k _)

theorem bala_ternary (k : ℕ) (e : ℤ) (he : e=1 ∨ e= -1) :
    sequence e 1 (3^(k+1)-1) ≡ 1 [ZMOD (3:ℤ)^(k+4)] := by
  apply shift_sequence (p:=3) (by decide) k e he
  apply ternary_exponent
  apply dvd_mul_of_dvd_right
  exact_mod_cast dvd_pow_self 3 (by omega : k+1≠0)

theorem A364301 (hp5 : 5 ≤ p) (k : ℕ) :
    let q := p^(k+1)
    sequence (-1) 0 q ≡ 2*(q:ℤ)-1 [ZMOD (p:ℤ)^(k+4)] ∧
    sequence (-1) 0 (q-p^k) ≡ 1 [ZMOD (p:ℤ)^(k+3)] := bala_unshifted hp5 k _ (Or.inr rfl)

theorem A364116 (hp5 : 5 ≤ p) (k : ℕ) :
    let q := p^(k+1)
    sequence 1 0 q ≡ 2*(q:ℤ)+1 [ZMOD (p:ℤ)^(k+4)] ∧
    sequence 1 0 (q-p^k) ≡ 1 [ZMOD (p:ℤ)^(k+3)] := bala_unshifted hp5 k _ (Or.inl rfl)

theorem A364302 (hp5 : 5 ≤ p) (k : ℕ) :
    let q := p^(k+1)
    sequence (-1) 1 q ≡ 2*(q:ℤ)+1 [ZMOD (p:ℤ)^3] ∧
    sequence (-1) 1 (q-1) ≡ 1 [ZMOD (p:ℤ)^(k+4)] := by
  simpa [show ∀ z:ℤ, z+2+ -1=z+1 by intro; omega] using bala_shifted hp5 k (-1) (Or.inr rfl)

theorem A364117 (hp5 : 5 ≤ p) (k : ℕ) :
    let q := p^(k+1)
    sequence 1 1 q ≡ 2*(q:ℤ)+3 [ZMOD (p:ℤ)^3] ∧
    sequence 1 1 (q-1) ≡ 1 [ZMOD (p:ℤ)^(k+4)] := by
  simpa [add_assoc] using bala_shifted hp5 k 1 (Or.inl rfl)

theorem A364302_at_three (k : ℕ) :
    sequence (-1) 1 (3^(k+1)-1) ≡ 1 [ZMOD (3:ℤ)^(k+4)] := bala_ternary k _ (Or.inr rfl)

theorem A364117_at_three (k : ℕ) :
    sequence 1 1 (3^(k+1)-1) ≡ 1 [ZMOD (3:ℤ)^(k+4)] := bala_ternary k _ (Or.inl rfl)

theorem A364116_at_three : sequence 1 0 3 = 5623 ∧
    sequence 1 0 3 % 81 = 34 ∧ ¬ sequence 1 0 3 ≡ 7 [ZMOD 81] := by
  norm_num [sequence_eq,A364116_counterexample,Int.ModEq]

theorem A364116_at_two : sequence 1 0 2 = 73 ∧ ¬ sequence 1 0 2 ≡ 5 [ZMOD 16] := by
  norm_num [sequence_eq,B_two,Int.ModEq]

theorem A364301_at_two : sequence (-1) 0 1 = 1 := by norm_num [sequence_eq,B_one]

end LegendrePowers