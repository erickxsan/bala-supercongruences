import AperyTowerTriangular

namespace AperyTowerHarmonic
open Finset AperyExpTransport AperyBernoulli OeisA363986Part23

def term (p d k : ℕ) : ℚ := if p∣k then 0 else ((k:ℚ)⁻¹)^d
def units (p d N : ℕ) : ℚ := ∑ k ∈ range N, term p d k
variable {p : ℕ} [Fact p.Prime]

private theorem residue (d k : ℕ) (hd : d≠0) :
    represents p (term p d k) ((k:ZMod p)⁻¹^d) := by
  by_cases h : p∣k
  · have z := (ZMod.natCast_eq_zero_iff k p).mpr h
    simpa [term,h,z,hd] using (rep_zero (p:=p))
  · have pow (n : ℕ) : represents p ((k:ℚ)⁻¹^n) ((k:ZMod p)⁻¹^n) := by
      induction n with
      | zero => simpa using rep_nat (p:=p) 1
      | succ n ih => rw [pow_succ,pow_succ]; exact rep_mul ih (rep_inv k h)
    simpa [term,h] using pow d

theorem units_vanish (d N : ℕ) (hd : 0<d) (hlt : d<p-1) (hN : p∣N) :
    pDvdRat p 1 (units p d N) := by
  obtain ⟨t,rfl⟩ := hN
  have r := rep_sum (range (p*t)) (fun k _ => residue (p:=p) d k hd.ne')
  have eqn := Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x : ZMod p => x^d)
  have z := (AperyResidues.sum_range_field (fun x : ZMod p => x⁻¹^d)).trans
    (eqn.trans (FiniteField.sum_pow_lt_card_sub_one _ d (by simpa using hlt)))
  rw [AperyLucas.rectangles] at r
  have zero : (∑ k ∈ range (p*t), (k:ZMod p)⁻¹^d)=0 := by
    rw [AperyLucas.rectangles]
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add,z,sum_const_zero]
  rw [zero] at r
  rw [units,AperyLucas.rectangles]
  exact rep_to_zero r

private theorem nat_digit (d : ℕ) (hd : d<p-1) :
    pDvdRat p 1 (∑ j ∈ range p, (j:ℚ)^d) := by
  have r := rep_sum (range p) (fun j _ => rep_nat_pow (p:=p) j d)
  have z := (AperyResidues.sum_range_field (fun x : ZMod p => x^d)).trans
    (FiniteField.sum_pow_lt_card_sub_one _ d (by simpa using hd))
  rw [z] at r
  exact rep_to_zero r

private theorem shift_square (s j k : ℕ) (hs : 1 ≤ s) :
    let N := p^s
    let x : ℚ := ↑(N*j)
    pDvdRat p (s+2) (term p 2 (N*j+k) -
      (term p 2 k-2*x*term p 3 k+3*x^2*term p 4 k)) := by
  intro N x
  have hm : p∣N*j := dvd_mul_of_dvd_left (by simpa [N] using pow_dvd_pow p hs) _
  by_cases h : p∣k
  · simp [term,h,dvd_add hm h,pDvdRat_zero]
  have hn : ¬p∣N*j+k := fun hh => h ((Nat.dvd_add_iff_right hm).mpr hh)
  have ik := rep_integral (rep_inv k h)
  have ix := rep_integral (rep_inv (N*j+k) hn)
  have xx : pDvdRat p s x := by
    simpa [x,N] using pDvdRat_mul (prime_power (p:=p) s) (pDvdRat_of_int_zero p (j:ℤ))
  have coef : pDvdRat p 0 (-(4*(k:ℚ)+3*x)) := by
    convert pDvdRat_of_int_zero p (-(4*(k:ℤ)+3*(↑(N*j):ℤ))) using 1
    push_cast
    simp [x]
  have b := pDvdRat_mul (pDvdRat_mul (pDvdRat_mul (pDvdRat_pow xx 3) coef)
    (pDvdRat_pow ik 4)) (pDvdRat_pow ix 2)
  have k0 : (k:ℚ)≠0 := by exact_mod_cast (fun e => h (e ▸ dvd_zero p) : k≠0)
  have n0 : (↑(N*j+k):ℚ)≠0 := by exact_mod_cast (fun e => hn (e ▸ dvd_zero p) : N*j+k≠0)
  convert pDvdRat_mono (show s+2≤3*s+0+4*0+2*0 by omega) b using 1
  simp only [term,if_neg h,if_neg hn,x]
  field_simp [n0,k0]
  push_cast
  ring

/-- Passing from one pure power to the next keeps the leading digit of
the unit reciprocal-square sum divided by the length of the block. -/
theorem unit_square_step (hp : 7 ≤ p) (s : ℕ) (hs : 1 ≤ s) :
    pDvdRat p (s+2) (units p 2 (p^(s+1)) - (p:ℚ)*units p 2 (p^s)) := by
  let N := p^s
  have hn : p ∣ N := by simpa [N] using pow_dvd_pow p hs
  have cube := units_vanish (p:=p) 3 N (by decide) (by omega) hn
  have quart := units_vanish (p:=p) 4 N (by decide) (by omega) hn
  have digit := nat_digit (p:=p) 1 (by omega)
  simp only [pow_one] at digit
  have lin := pDvdRat_mul (pDvdRat_mul (pDvdRat_mul (pDvdRat_of_int_zero p (2:ℤ))
    (prime_power (p:=p) s)) digit) cube
  have quad := pDvdRat_mul (pDvdRat_mul (pDvdRat_mul (pDvdRat_of_int_zero p (3:ℤ))
    (pDvdRat_pow (prime_power (p:=p) s) 2)) (pDvdRat_sum (s:=range p)
      (fun j _ => pDvdRat_pow (pDvdRat_of_int_zero p (j:ℤ)) 2))) quart
  have err := pDvdRat_sum (s:=range p) (fun j _ => pDvdRat_sum (s:=range N)
    (fun k _ => shift_square (p:=p) s j k hs))
  change pDvdRat p (s+2) (∑ j ∈ range p, ∑ k ∈ range N,
    (term p 2 (N*j+k) - (term p 2 k-2*(↑(N*j):ℚ)*term p 3 k+
      3*(↑(N*j):ℚ)^2*term p 4 k))) at err
  simp only [Nat.cast_mul,mul_pow, sum_sub_distrib,sum_add_distrib, ← mul_sum,
    mul_assoc, ← sum_mul, sum_const,card_range,nsmul_eq_mul] at err
  have l := pDvdRat_mono (show s+2 ≤ 0+s+1+1 by omega) lin
  have q := pDvdRat_mono (show s+2 ≤ 0+2*s+2*0+1 by omega) quad
  convert pDvdRat_add (pDvdRat_sub err l) q using 1
  rw [pow_succ,units,AperyLucas.rectangles]
  dsimp only [units,N] at *
  push_cast at *
  ring

theorem unit_square_scale (hp : 7 ≤ p) (a : ℕ) :
    pDvdRat p (a+2) (units p 2 (p^(a+1)) - (p:ℚ)^a * units p 2 p) := by
  induction a with
  | zero => simpa using pDvdRat_zero p 2
  | succ a ih =>
    have h := pDvdRat_mul (prime_power (p:=p) 1) ih
    have b := unit_square_step hp (a+1) (by omega)
    convert pDvdRat_add b (pDvdRat_mono (show a+1+2 ≤ 1+(a+2) by omega) h) using 1
    rw [pow_one,pow_succ (p:ℚ) a]
    ring

/-- Prefix estimate for the reciprocal squares up to an arbitrary
multiple of a pure power. -/
theorem square_prefix (hp : 7 ≤ p) (a t : ℕ) :
    pDvdRat p (a+2) (units p 2 (p^(a+1)*t) - (t:ℚ)*(p:ℚ)^a*units p 2 p) := by
  let N := p^(a+1)
  have hn : p ∣ N := by dsimp [N]; rw [pow_succ']; exact dvd_mul_right .. 
  have cube := units_vanish (p:=p) 3 N (by decide) (by omega) hn
  have quart := units_vanish (p:=p) 4 N (by decide) (by omega) hn
  have err := pDvdRat_sum (s:=range t) (fun j _ => pDvdRat_sum (s:=range N)
    (fun k _ => shift_square (p:=p) (a+1) j k (by omega)))
  change pDvdRat p (a+1+2) (∑ j ∈ range t, ∑ k ∈ range N,
    (term p 2 (N*j+k) - (term p 2 k-2*(↑(N*j):ℚ)*term p 3 k+
      3*(↑(N*j):ℚ)^2*term p 4 k))) at err
  simp only [Nat.cast_mul,mul_pow,sum_sub_distrib,sum_add_distrib,←mul_sum,
    mul_assoc,←sum_mul,sum_const,card_range,nsmul_eq_mul] at err
  have l := pDvdRat_mul (pDvdRat_mul (pDvdRat_mul (pDvdRat_of_int_zero p (2:ℤ))
    (prime_power (p:=p) (a+1))) (pDvdRat_sum (s:=range t)
    (fun j _ => pDvdRat_of_int_zero p (j:ℤ)))) cube
  have q := pDvdRat_mul (pDvdRat_mul (pDvdRat_mul (pDvdRat_of_int_zero p (3:ℤ))
    (pDvdRat_pow (prime_power (p:=p) (a+1)) 2)) (pDvdRat_sum (s:=range t)
    (fun j _ => pDvdRat_pow (pDvdRat_of_int_zero p (j:ℤ)) 2))) quart
  have z := pDvdRat_add (pDvdRat_sub (pDvdRat_mono (show a+2 ≤ a+1+2 by omega) err)
    (pDvdRat_mono (show a+2 ≤ 0+(a+1)+0+1 by omega) l))
    (pDvdRat_mono (show a+2 ≤ 0+2*(a+1)+2*0+1 by omega) q)
  have main := pDvdRat_mul (pDvdRat_of_int_zero p (t:ℤ)) (unit_square_scale hp a)
  rw [zero_add] at main
  convert pDvdRat_add z main using 1
  rw [units,AperyLucas.rectangles]
  dsimp only [units,N] at *
  push_cast at *
  ring

/-- Reflection of the reciprocal-unit prefix at a multiple of p^s.
The cubic term cancels over each complete residue block. -/
theorem reflect_prefix (hp : 7 ≤ p) (N s : ℕ) (hs : 1 ≤ s) (hd : p^s ∣ N) :
    pDvdRat p (2*s+1) (2*units p 1 N + (N:ℚ)*units p 2 N) := by
  have hn : p ∣ N := dvd_trans (by simpa using pow_dvd_pow p hs) hd
  have v : pDvdRat p s (N:ℚ) := pDvdRat_of_int (N:ℤ) (by exact_mod_cast hd)
  have each (k : ℕ) (hk : k ∈ range (N+1)) :
      pDvdRat p (2*s+1) (term p 1 (N-k)+term p 1 k+
        (N:ℚ)*term p 2 k+(N:ℚ)^2*term p 3 k) := by
    have le : k ≤ N := Nat.le_of_lt_succ (mem_range.mp hk)
    by_cases h : p ∣ k
    · simp [term,h,Nat.dvd_sub hn h,pDvdRat_zero]
    have h' : ¬p ∣ N-k := by
      intro d
      exact h (by simpa [Nat.sub_sub_self le] using Nat.dvd_sub hn d)
    have z := pDvdRat_mul (pDvdRat_mul (pDvdRat_pow v 3) (pDvdRat_pow (rep_integral (rep_inv k h)) 3))
      (rep_integral (rep_inv (N-k) h'))
    have n1 : (k:ℚ)≠0 := by exact_mod_cast (fun e => h (e ▸ dvd_zero _) : k≠0)
    have n2 : ((N-k:ℕ):ℚ)≠0 := by exact_mod_cast (fun e => h' (e ▸ dvd_zero _) : N-k≠0)
    convert pDvdRat_mono (show 2*s+1 ≤ 3*s+3*0+0 by omega) z using 1
    simp only [term,if_neg h,if_neg h',pow_one]
    field_simp [n1,n2]
    push_cast [le]
    ring
  have all := pDvdRat_sum each
  have reflected := sum_range_reflect (term p 1) (N+1)
  simp only [Nat.add_sub_cancel] at reflected
  simp only [sum_add_distrib,←mul_sum] at all
  rw [reflected] at all
  simp only [sum_range_succ,term,if_pos hn,add_zero] at all
  have cube := pDvdRat_mul (pDvdRat_pow v 2) (units_vanish (p:=p) 3 N (by decide) (by omega) hn)
  convert pDvdRat_sub all cube using 1
  dsimp only [units,term]
  ring

theorem first_prefix (hp : 7 ≤ p) (a t : ℕ) :
    let N := p^(a+1)*t
    pDvdRat p (2*(a+1)+1) (2*units p 1 N + (N:ℚ)*(t:ℚ)*(p:ℚ)^a*units p 2 p) := by
  intro N
  have hd : p^(a+1) ∣ N := dvd_mul_right ..
  have v : pDvdRat p (a+1) (N:ℚ) := pDvdRat_of_int (N:ℤ) (by exact_mod_cast hd)
  have err := pDvdRat_mul v (square_prefix hp a t)
  convert pDvdRat_sub (reflect_prefix hp N (a+1) (by omega) hd)
    (pDvdRat_mono (show 2*(a+1)+1 ≤ (a+1)+(a+2) by omega) err) using 1
  dsimp only [N]
  ring

#print axioms square_prefix
#print axioms first_prefix

private theorem powerSum_range (n : ℕ) (hn : 0 < n) :
    powerSum 2 (n-1) = ∑ k ∈ range n, ((k:ℚ)⁻¹)^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [sum_range_succ',powerSum,invAt]

private theorem remove_multiples (t : ℕ) :
    (∑ k ∈ range (p*t), ((k:ℚ)⁻¹)^2) - ((p:ℚ)⁻¹)^2*(∑ k ∈ range t, ((k:ℚ)⁻¹)^2)
      = units p 2 (p*t) := by
  rw [units,AperyLucas.rectangles,AperyLucas.rectangles,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have pos := (Fact.out : p.Prime).pos
  obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  conv_lhs => arg 1; rw [hq,sum_range_succ',←hq]
  conv_rhs => rw [hq,sum_range_succ',←hq]
  have u (j : ℕ) (hj : j<q) : ¬p∣p*i+(j+1) :=
    fun h => Nat.not_dvd_of_pos_of_lt (by omega : 0<j+1) (by omega : j+1<p)
      ((Nat.dvd_add_iff_right (dvd_mul_right p i)).mpr h)
  have equ : (∑ j ∈ range q, term p 2 (p*i+(j+1))) =
      ∑ j ∈ range q, ((↑(p*i+(j+1)):ℚ)⁻¹)^2 :=
    sum_congr rfl (fun j hj => if_neg (u j (mem_range.mp hj)))
  rw [equ]
  simp [term,mul_pow]
  ring

/-- The harmonic contribution in R15, at the precision of one
normalized cubic digit. This includes the transition from 1 to p. -/
theorem harmonic_endpoint_digit (hp : 7 ≤ p) (a : ℕ) :
    let m := p^(a+1)
    let t := p^a
    pDvdRat p (3*(a+1)+1)
      ((m:ℚ)^2 * powerSum 2 (m-1) - (t:ℚ)^2 * powerSum 2 (t-1) -
        (m:ℚ)^2*(t:ℚ)*powerSum 2 (p-1)) := by
  intro m t
  have pm : m=p*t := pow_succ' .. 
  have pn := (Fact.out : p.Prime).pos
  have nz : (p:ℚ) ≠ 0 := by positivity
  have base : units p 2 p = powerSum 2 (p-1) := by
    simpa [powerSum_range _ pn] using (remove_multiples (p:=p) 1).symm
  have h := pDvdRat_mul (pDvdRat_pow (prime_power (p:=p) (a+1)) 2) (unit_square_scale hp a)
  rw [base] at h
  have eqn := remove_multiples (p:=p) t
  rw [←pm,←powerSum_range m (pow_pos pn _),←powerSum_range t (pow_pos pn _)] at eqn
  change _ = units p 2 (p^(a+1)) at eqn
  rw [←eqn] at h
  convert pDvdRat_mono (show 3*(a+1)+1 ≤ 2*(a+1)+(a+2) by omega) h using 1
  rw [show (p:ℚ)^(a+1)=(m:ℚ) by simp [m],show (p:ℚ)^a=(t:ℚ) by simp [t]]
  push_cast [pm]
  field_simp

#print axioms harmonic_endpoint_digit
#print axioms unit_square_step
#print axioms units_vanish
end AperyTowerHarmonic
