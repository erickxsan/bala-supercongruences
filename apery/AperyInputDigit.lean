import AperySignedDigit
import AperySignedInputs

namespace AperySigned
open Finset OMA.S_oeis_a363984 OMA.S_oeis_a363984.Whipple OeisA363986Part23 AperyBernoulli
open AperyDiagonal AperyReflection
variable {p : ℕ} [Fact p.Prime]

private theorem E_top_next (n : ℕ) : E (n:ℤ) (n+1)=0 := by
  simp [E,Ring.choose_natCast,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]

private theorem neg_last (n : ℕ) (hn : 0<n) : P (-(n:ℤ)) n=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [P]

private theorem trim_total (x : ℤ) (n : ℕ) (ht : term x (n+1)=0) :
    total x (n+1)=total x n := by simp [total,sum_range_succ,ht]

private theorem positive_digit (hp : 7≤p) (n : ℕ) (hn : 0<n) :
    pDvdRat p 4 ((BN (p*n):ℚ)-BN n-correction p*n^3*((BN (n-1):ℚ)-2*BN n)) := by
  have w : weight (n:ℤ) n=0 := by simp [weight,neg_last n hn]
  have e : boundaryTerm (n:ℤ) (n+1)=0 := by simp [boundaryTerm,middleTerm,E_top_next]
  have h := full_digit hp (n:ℤ) n (by exact_mod_cast hn.ne') w e
  have prev : total ((n:ℤ)-1) n=(BN (n-1):ℤ) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp only [Nat.succ_sub_one,Nat.cast_add_one,add_sub_cancel_right]
    rw [trim_total (j:ℤ) j (by simp [term,E_top_next]),positive_total]
  rw [show (n:ℤ)*p=↑(p*n:ℕ) by push_cast; ring,positive_total,positive_total,prev] at h
  exact_mod_cast h

private theorem negative_digit (hp : 7≤p) (n : ℕ) (hn : 0<n) :
    pDvdRat p 4 ((BN (p*n-1):ℚ)-BN (n-1)-correction p*n^3*((BN n:ℚ)+2*BN (n-1))) := by
  have w : weight (-(n:ℤ)) n=0 := by simp [weight,neg_last n hn]
  have e : P (-(n:ℤ)-1) (n+1)=0 := by simp [P]
  have h := full_digit hp (-(n:ℤ)) n (by exact neg_ne_zero.mpr (by exact_mod_cast hn.ne')) w
    (by simp [boundaryTerm,middleTerm,e])
  have prev : total (-(n:ℤ)-1) n=(-1)^n*(BN n:ℤ) := by
    have hi := negative_total n
    rw [show -((n+1:ℕ):ℤ)= -(n:ℤ)-1 by push_cast; ring,
      trim_total _ n (by simp [term,e])] at hi
    exact hi
  have ident (t : ℕ) (ht : 0<t) : total (-(t:ℤ)) t=(-1)^(t-1)*(BN (t-1):ℤ) := by
    have hh := negative_total (t-1); rwa [Nat.sub_add_cancel ht] at hh
  have pn := Nat.mul_pos (Fact.out : p.Prime).pos hn
  have sign : (-1:ℚ)^(p*n-1)=(-1)^(n-1) := by
    have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    apply mul_right_cancel₀ (show (-1:ℚ)≠0 by norm_num)
    rw [← pow_succ,← pow_succ,Nat.sub_add_cancel pn,Nat.sub_add_cancel hn,pow_mul,odd.neg_one_pow]
  rw [show -(n:ℤ)*p = -↑(p*n:ℕ) by push_cast; ring,ident _ pn,ident _ hn,prev] at h
  push_cast at h
  have minus : (-1:ℚ)^n= -((-1:ℚ)^(n-1)) := by
    conv => lhs; rw [← Nat.sub_add_cancel hn]
    rw [pow_succ]; ring
  rw [sign,minus] at h
  have h' := pDvdRat_mul (pDvdRat_of_int_zero p ((-1:ℤ)^(n-1))) h
  have S : ((-1:ℚ)^(n-1))^2=1 := by rw [←pow_mul,pow_mul',neg_one_sq,one_pow]
  convert h' using 1
  push_cast
  linear_combination -( (BN (p*n-1):ℚ)-BN (n-1)-correction p*n^3*((BN n:ℚ)+2*BN (n-1)) )*S

/-- The two first digits of the scaled input, on the original binomial definition. -/
theorem input_digit (hp : 7≤p) (s : Bool) (n : ℕ) (hn : 0<n) :
    pDvdRat p 4 ((input s (p*n):ℚ)-input s n-correction p*n^3*
      (if s then (BN (n-1):ℚ) else -(BN n:ℚ))) := by
  have h := positive_digit hp n hn
  have g := negative_digit hp n hn
  have en (k : ℕ) (hk : 0<k) := AperyInputs.linear_input (k-1) s
  have pn := Nat.mul_pos (Fact.out : p.Prime).pos hn
  have a := en _ pn
  have b := en _ hn
  rw [Nat.sub_add_cancel pn] at a
  rw [Nat.sub_add_cancel hn] at b
  have bnat (k : ℕ) : AperyInputs.B k=(BN k:ℚ) := by simp [AperyInputs.B,BN]
  simp only [bnat] at a b
  have inv := pDvdRat_inv_nat (p:=p) (by decide : 0<5) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  cases s
  · have e := pDvdRat_mul inv (pDvdRat_sub (pDvdRat_add h h) g)
    convert e using 1
    simp only [Bool.false_eq_true,if_false] at *
    push_cast
    linear_combination (norm := ring) (1/5:ℚ)*(a-b)
  · have e := pDvdRat_mul inv (pDvdRat_add h (pDvdRat_add g g))
    convert e using 1
    simp only [if_true] at *
    push_cast
    linear_combination (norm := ring) (1/5:ℚ)*(a-b)

#print axioms input_digit
end AperySigned

