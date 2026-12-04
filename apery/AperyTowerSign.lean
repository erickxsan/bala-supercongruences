import AperyTowerPair
import AperyTowerTraceGain

namespace AperyTowerPair
open Finset Matrix PowerSeries AperyDiagonal AperyExpTransport AperyTowerTransport
open AperyTowerMatrix AperyReflection OeisA363986Part23
open scoped PowerSeries

private theorem input_rows (j : ℕ) (hj : j≠0) :
    c true j = (orbit j 0+2*orbit j 1)/5 ∧
    c false j = (2*orbit j 0-orbit j 1)/5 := by
  have bn (k : ℕ) : AperyInputs.B k=(BN k:ℚ) := by simp [AperyInputs.B,BN]
  have A := AperyInputs.linear_input (j-1) true
  have B := AperyInputs.linear_input (j-1) false
  rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)] at A B
  simp only [if_true,Bool.false_eq_true,if_false,bn,one_mul] at A B
  change c true j=(_+2*(if j=0 then 0 else (BN (j-1):ℚ)))/5 ∧ _
  simp [c,orbit,hj] at *
  constructor <;> linarith

theorem input_dot {j l : ℕ} (hj : j≠0) (hl : l≠0) :
    c true j*c true l+c false j*c false l=dotProduct (orbit j) (orbit l)/5 := by
  obtain ⟨aj,bj⟩ := input_rows j hj
  obtain ⟨al,bl⟩ := input_rows l hl
  rw [aj,bj,al,bl]
  simp only [dotProduct,Fin.sum_univ_two]
  ring

variable {p : ℕ} [Fact p.Prime]

private theorem invUnit (hp : 7 ≤ p) : pDvdRat p 0 ((5:ℚ)⁻¹) :=
  pDvdRat_inv_nat (d:=5) (by decide : 0<5) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0<5) (by omega : 5<p)))

private theorem inv_off {j : ℕ} (hj : ¬p∣j) : pDvdRat p 0 ((j:ℚ)⁻¹) :=
  pDvdRat_inv_nat (Nat.pos_of_ne_zero (fun e => hj (e ▸ dvd_zero _)))
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hj)

/-- The two unit-index squares cancel at the precision of the obstruction. -/
theorem unit_sign (hp : 7 ≤ p) {a M : ℕ} (hm : p^a∣M) :
    pDvdRat p (a+1) (unitSum p true M+unitSum p false M) := by
  let N := p*M
  have cut : p^(a+1)∣N := by rwa [pow_succ',Nat.mul_dvd_mul_iff_left (Fact.out : p.Prime).pos]
  simp only [unitSum,pow_two,coeff_mul,←sum_add_distrib]
  apply pDvdRat_sum
  rintro ⟨j,l⟩ hv
  have sum : j+l=N := by simpa using hv
  by_cases hj : p∣j
  · simp [unitLog,hj,pDvdRat_zero]
  have hl : ¬p∣l := fun h => hj ((Nat.dvd_add_iff_left h).mpr (sum ▸ dvd_mul_right p M))
  have nzj : j≠0 := fun e => hj (e ▸ dvd_zero _)
  have nzl : l≠0 := fun e => hl (e ▸ dvd_zero _)
  have bound := (trace_gain hp 0 (a+1) N j cut (by omega)).1
  have z := pDvdRat_mul bound (pDvdRat_mul (invUnit hp)
    (pDvdRat_mul (pDvdRat_pow (inv_off hj) 3) (inv_off hl)))
  simp only [Nat.mul_zero,Nat.add_zero] at z
  have dot := input_dot nzj nzl
  have sub : N-j=l := by omega
  rw [traceValue,sub,pow_zero,one_mul,one_mul] at z
  simp only [unitLog,coeff_mk,if_neg hj,if_neg hl]
  rw [show dotProduct (orbit j) (orbit l)=5*(c true j*c true l+c false j*c false l) by linarith] at z
  simp only [c,if_neg nzj,if_neg nzl] at z
  convert z using 1
  field_simp [show (j:ℚ)≠0 by exact_mod_cast nzj,show (l:ℚ)≠0 by exact_mod_cast nzl]

/-- Complementary offsets j,l below the cutoff contribute a difference of traces at
successive scales. Its two denominators lose exactly 2v_p(j) digits. -/
theorem jump_sign (hp : 7 ≤ p) {a M j l : ℕ} (hm : p^a∣M) (sum : j+l=M)
    (low : ¬p^a∣j) : pDvdRat p (a+3) (jump p true j l+jump p false j l) := by
  have zj : j≠0 := fun e => low (e ▸ dvd_zero _)
  have zl : l≠0 := by intro z; rw [z,add_zero] at sum; exact low (sum ▸ hm)
  let b := padicValNat p j
  obtain ⟨eqv,lt⟩ := complementary_val hm sum zj zl low
  obtain ⟨h,jh⟩ := pow_padicValNat_dvd (p:=p) (n:=j)
  obtain ⟨k,lk⟩ := (show p^b∣l from (padicValNat_dvd_iff_le zl).mpr eqv.ge)
  have hj : ¬p∣h := by
    rintro ⟨t,rfl⟩
    have dvd : p^(b+1)∣j := ⟨t,by rw [jh,pow_succ]; ring⟩
    have bad := (padicValNat_dvd_iff_le zj).mp dvd
    dsimp only [b] at bad
    omega
  have Mval : M=p^b*(h+k) := by rw [←sum,jh,lk,Nat.mul_add]
  have cut : p^(a-b)∣h+k := by
    have e : p^b*p^(a-b)∣p^b*(h+k) := by rwa [←pow_add,Nat.add_sub_of_le (show b≤a from lt.le),←Mval]
    exact (Nat.mul_dvd_mul_iff_left (pow_pos (Fact.out : p.Prime).pos _)).mp e
  have est := (trace_gain hp b (a-b) (h+k) h cut (by omega)).2
  have z := pDvdRat_mul est (pDvdRat_mul (invUnit hp) (pDvdRat_pow (inv_off hj) 2))
  simp only [Nat.mul_zero,Nat.add_zero] at z
  have e1 : p^(b+1)*h=p*j := by rw [jh,pow_succ']; ring
  have e2 : p^(b+1)*k=p*l := by rw [lk,pow_succ']; ring
  have jd : dotProduct (orbit j) (orbit l)/5=c true j*c true l+c false j*c false l := (input_dot zj zl).symm
  have pd := input_dot (mul_ne_zero (Fact.out : p.Prime).ne_zero zj) (mul_ne_zero (Fact.out : p.Prime).ne_zero zl)
  change j=p^b*h at jh
  simp only [traceValue,Nat.add_sub_cancel_left,e1,e2,←jh,←lk] at z
  have hq : (h:ℚ)≠0 := by exact_mod_cast (show h≠0 from fun e => hj (e ▸ dvd_zero _))
  have num : pDvdRat p (a+3+2*b)
      ((c true (p*j)*c true (p*l)+c false (p*j)*c false (p*l))-
       (c true j*c true l+c false j*c false l)) := by
    rw [←jd,pd]
    convert pDvdRat_mono (by omega : a+3+2*b≤a-b+3*(b+1)) z using 1
    field_simp [hq]
  have dvj := pDvdRat_div_nat (Fact.out : p.Prime) (Nat.pos_of_ne_zero zj) (le_refl b)
    (show b≤a+3+2*b by omega) num
  have dvl := pDvdRat_div_nat (Fact.out : p.Prime) (Nat.pos_of_ne_zero zl) eqv.le
    (show b≤a+3+2*b-b by omega) dvj
  convert pDvdRat_mono (show a+3≤a+3+2*b-b-b by omega) dvl using 1
  unfold jump
  ring

/-- At every multiple of p^a the unresolved digits of the two full
obstruction coefficients are opposite. -/
theorem obstruction_sign (hp : 7 ≤ p) {a M : ℕ} (hm : p^a∣M) :
    pDvdRat p (a+3) (coeff M (obstruction p (Fact.out : p.Prime).ne_zero true)+
      coeff M (obstruction p (Fact.out : p.Prime).ne_zero false)) := by
  have m : pDvdRat p (a+3) (multipleSum p a true M+multipleSum p a false M) := by
    simp only [multipleSum,←sum_add_distrib]
    apply pDvdRat_sum
    intro v hv
    by_cases e : p^a∣v.1
    · simp [e,pDvdRat_zero]
    · simpa only [if_neg e] using jump_sign hp (j:=v.1) (l:=v.2) hm (by simpa using hv) e
  have u := pDvdRat_mul (AperyBernoulli.prime_power (p:=p) 2) (unit_sign hp hm)
  rw [show 2+(a+1)=a+3 by omega] at u
  have h := pDvdRat_add (pDvdRat_add (bilinear_obstruction hp true hm) (bilinear_obstruction hp false hm))
    (pDvdRat_add u m)
  have half := pDvdRat_inv_nat (p:=p) (by decide : 0<2) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  convert pDvdRat_mul half h using 1
  · omega
  · ring

#print axioms obstruction_sign
end AperyTowerPair
