import AperyCubicScale
import AperyBilateral
namespace AperySigned
open Finset OMA.S_oeis_a363984 OMA.S_oeis_a363984.Whipple OeisA363986Part23
open AperyDiagonal AperyReflection AperyExpTransport

theorem positive_total (n : ℕ) : total n n = (BN n : ℤ) := by
  simp only [total,term,BN,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
  apply sum_congr rfl; intro k _
  simp only [Whipple.E,P,Ring.choose_natCast,← Nat.cast_add,mul_pow,← pow_mul (-1:ℤ) k 2,
    Nat.mul_comm k 2,pow_mul,neg_one_sq,one_pow,one_mul]

theorem negative_total (n : ℕ) : total (-((n+1:ℕ):ℤ)) (n+1) = (-1)^n*(BN n:ℤ) := by
  rw [← AperyBilateral.alternating,total,sum_range_succ]
  have last : term (-((n+1:ℕ):ℤ)) (n+1)=0 := by
    simp [term,P,Ring.choose_zero_right] 
  rw [last,add_zero]
  apply sum_congr rfl
  intro j hj
  have h1 : Whipple.E (-((n+1:ℕ):ℤ)) j = (n+j).choose j := by
    rw [Whipple.E,Ring.choose_neg]
    change (-1:ℤ)^j * (((Int.negOnePow j : ℤˣ):ℤ) * Ring.choose _ j) = _
    rw [Int.coe_negOnePow_natCast,← mul_assoc,← pow_add,← two_mul,pow_mul,neg_one_sq,one_pow,one_mul]
    rw [show ((n+1:ℕ):ℤ)+j-1=↑(n+j:ℕ) by push_cast; ring,Ring.choose_natCast]
  have h2 : P (-((n+1:ℕ):ℤ)) j = (-1)^j*(n.choose j : ℤ) := by
    rw [P,show -((n+1:ℕ):ℤ)+j= -(((n+1:ℕ):ℤ)-j) by ring,Ring.choose_neg]
    change ((Int.negOnePow j : ℤˣ):ℤ)*Ring.choose _ j = _
    rw [Int.coe_negOnePow_natCast,show ((n+1:ℕ):ℤ)-j+j-1=(n:ℤ) by push_cast; ring,Ring.choose_natCast]
  rw [term,h1,h2]; ring

variable {p : ℕ} [Fact p.Prime]

private theorem Bscale (hp : 7≤p) (n v : ℕ) (hn : 0<n) (hv : p^v ∣ n) :
    pDvdRat p (3+3*v) ((BN (p*n) : ℚ)-BN n) ∧
    pDvdRat p (3+3*v) ((BN (p*n-1) : ℚ)-BN (n-1)) := by
  have hx : (p:ℤ)^v ∣ (n:ℤ) := by exact_mod_cast hv
  have hn' : 0<p*n := Nat.mul_pos (Fact.out : p.Prime).pos hn
  constructor
  · have h := cubic_scale hp n n v hx hv
    rw [show (n:ℤ)*p=↑(p*n:ℕ) by push_cast; ring,positive_total,positive_total] at h
    exact_mod_cast h
  · have ident (t : ℕ) (ht : 0<t) : total (-(t:ℤ)) t=(-1)^(t-1)*(BN (t-1):ℤ) := by
      have h := negative_total (t-1); rwa [Nat.sub_add_cancel ht] at h
    have h := cubic_scale hp (-(n:ℤ)) n v (dvd_neg.mpr hx) hv
    rw [show -(n:ℤ)*p = -↑(p*n:ℕ) by push_cast; ring,ident _ hn',ident _ hn] at h
    have sign : (-1:ℚ)^(p*n-1)=(-1)^(n-1) := by
      have hpO := (Fact.out : p.Prime).odd_of_ne_two (by omega)
      have hh : (-1:ℚ)^(p*n)=(-1)^n := by rw [pow_mul,hpO.neg_one_pow]
      apply mul_right_cancel₀ (show (-1:ℚ)≠0 by norm_num)
      rw [← pow_succ,← pow_succ,Nat.sub_add_cancel hn',Nat.sub_add_cancel hn,hh]
    push_cast at h
    rw [sign,← mul_sub] at h
    rcases neg_one_pow_eq_or (R:=ℚ) (n-1) with e|e
    · simpa [e] using h
    · simpa [e] using pDvdRat_neg h

theorem normalized_inputs_extra (hp : 7≤p) (s : Bool) (n : ℕ) :
    pDvdRat p (3+2*padicValNat p n) (((input s (p*n):ℚ)-input s n)/n) := by
  by_cases hn : n=0
  · simp [hn,pDvdRat_zero]
  let v := padicValNat p n
  have hh := Bscale hp n v (by omega) pow_padicValNat_dvd
  have inputs (t : ℕ) (ht : 0<t) := AperyInputs.linear_input (t-1) s
  have pos : 0<p*n := Nat.mul_pos (Fact.out : p.Prime).pos (by omega)
  have h₁ := inputs (p*n) pos
  have h₂ := inputs n (by omega)
  rw [Nat.sub_add_cancel pos] at h₁
  rw [Nat.sub_add_cancel (by omega : 1≤n)] at h₂
  have eb (k : ℕ) : AperyInputs.B k = (BN k:ℚ) := by simp [AperyInputs.B,BN]
  simp only [eb] at h₁ h₂
  let a : ℤ := if s then 1 else 2
  let b : ℤ := if s then 2 else -1
  have ha := pDvdRat_mul (pDvdRat_of_int_zero p a) hh.1
  have hb := pDvdRat_mul (pDvdRat_of_int_zero p b) hh.2
  have h := pDvdRat_add ha hb
  have ec : (a:ℚ)*((BN (p*n):ℚ)-BN n)+(b:ℚ)*((BN (p*n-1):ℚ)-BN (n-1)) =
      5*((input s (p*n):ℚ)-input s n) := by
    cases s <;> norm_num [a,b] at h₁ h₂ ⊢ <;> linear_combination h₂-h₁
  rw [ec] at h
  have i5 : pDvdRat p 0 ((5:ℚ)⁻¹) := ⟨1,5,by decide,
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)),by norm_num⟩
  have hm := pDvdRat_mul i5 h
  simp only [Nat.zero_add] at hm
  rw [← mul_assoc,show (5:ℚ)⁻¹*5=1 by norm_num,one_mul] at hm
  have hh' := pDvdRat_div_nat (Fact.out : p.Prime) (Nat.pos_of_ne_zero hn) (le_refl v)
    (by omega : v ≤ 3+3*v) hm
  simpa [show 3+3*v-v = 3+2*v by omega,v] using hh'

theorem normalized_inputs (hp : 7≤p) (s : Bool) (n : ℕ) :
    pDvdRat p 3 (((input s (p*n):ℚ)-input s n)/n) :=
  pDvdRat_mono (by omega) (normalized_inputs_extra hp s n)

theorem height_one (hp : 7≤p) (s : Bool) (M : ℕ) :
    pDvdRat p 3 (u s (p*M)-u s M) :=
  height_one_reduction hp s M (normalized_inputs hp s)

#print axioms normalized_inputs_extra
#print axioms height_one
end AperySigned
