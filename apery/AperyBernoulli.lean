import AperyPrimitive
import Mathlib.NumberTheory.Bernoulli

namespace AperyBernoulli
open Finset OeisA363986Part23 AperyExpTransport
variable {p : ℕ} [Fact p.Prime]

theorem bernoulli_integral {k : ℕ} (hk : k+1<p) : pDvdRat p 0 (bernoulli k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k=0
    · simpa [h] using pDvdRat_of_int_zero p 1
    have rel := sum_bernoulli (k+1)
    rw [sum_range_succ,if_neg (by omega),Nat.choose_succ_self_right,Nat.cast_add,Nat.cast_one] at rel
    have rest := pDvdRat_sum (s:=range k) (fun i hi =>
      pDvdRat_mul (pDvdRat_of_int_zero p ((k+1).choose i:ℤ))
        (ih i (mem_range.mp hi) (by have := mem_range.mp hi; omega)))
    have inv := pDvdRat_inv_nat (p:=p) (Nat.succ_pos k)
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hk))
    have hh := pDvdRat_mul (pDvdRat_neg rest) inv
    convert hh using 1
    push_cast
    rw [show -(∑ i ∈ range k,((k+1).choose i:ℚ)*bernoulli i)=(k+1:ℚ)*bernoulli k by linarith]
    have nk : (k+1:ℚ)≠0 := by positivity
    field_simp

theorem rep_nat (n : ℕ) : represents p (n:ℚ) (n:ZMod p) := ⟨n,1,by simp,by simp,by simp⟩

theorem rep_nat_pow (n a : ℕ) : represents p ((n:ℚ)^a) ((n:ZMod p)^a) := by
  simpa only [Nat.cast_pow] using (rep_nat (p:=p) (n^a))

theorem rep_inv (n : ℕ) (hn : ¬p∣n) : represents p (n:ℚ)⁻¹ (n:ZMod p)⁻¹ := by
  have nz : (n:ZMod p)≠0 := fun e => hn ((ZMod.natCast_eq_zero_iff _ _).mp e)
  exact ⟨1,n,nz,by simp,by simp [nz]⟩

theorem rep_unique {q : ℚ} {x y : ZMod p} (h : represents p q x) (g : represents p q y) : x=y := by
  obtain ⟨a,b,hb,eq,ha⟩ := h
  obtain ⟨c,d,hd,eq',hc⟩ := g
  have bn : (b:ℚ)≠0 := by exact_mod_cast (fun e => hb (e ▸ Nat.cast_zero) : b ≠ 0)
  have dn : (d:ℚ)≠0 := by exact_mod_cast (fun e => hd (e ▸ Nat.cast_zero) : d ≠ 0)
  have cr : a*(d:ℤ)=c*(b:ℤ) := by exact_mod_cast (div_eq_div_iff bn dn).mp (eq.symm.trans eq')
  have cf := congrArg (Int.cast : ℤ → ZMod p) cr
  push_cast at cf
  rw [ha,hc] at cf
  apply mul_right_cancel₀ (mul_ne_zero hb hd)
  linear_combination cf

theorem integral_rep {q : ℚ} (h : pDvdRat p 0 q) : ∃ z : ZMod p, represents p q z := by
  obtain ⟨a,b,_,c,eq⟩ := h
  have nz : (b:ZMod p)≠0 := fun e => (Fact.out : p.Prime).coprime_iff_not_dvd.mp c ((ZMod.natCast_eq_zero_iff _ _).mp e)
  exact ⟨a/b,a,b,nz,by simpa using eq,by simp [nz]⟩

noncomputable def B (p k : ℕ) [Fact p.Prime] : ZMod p :=
  if h : k+1<p then (integral_rep (bernoulli_integral h)).choose else 0

theorem B_repr (k : ℕ) (hk : k+1<p) : represents p (bernoulli k) (B p k) := by
  simp only [B,dif_pos hk]
  exact (integral_rep (bernoulli_integral hk)).choose_spec

theorem faulhaber_mod (hp : 7≤p) (j : ℕ) :
    ∑ i ∈ range j, (i:ZMod p)^(p-2) =
    ∑ k ∈ range (p-1), B p k * ((p-1).choose k:ZMod p) * (j:ZMod p)^(p-1-k) / (p-1:ℕ) := by
  have left := rep_sum (range j) (fun i _ => rep_nat_pow (p:=p) i (p-2))
  have right := rep_sum (range (p-1)) (fun k hk =>
    rep_mul (rep_mul (rep_mul (B_repr k (by have := mem_range.mp hk; omega)) (rep_nat ((p-1).choose k)))
      (rep_nat_pow j (p-1-k))) (rep_inv (p:=p) (p-1) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))))
  have eq := sum_range_pow j (p-2)
  rw [show p-2+1=p-1 by omega] at eq
  simp only [←Nat.cast_add_one,show p-2+1=p-1 by omega,div_eq_mul_inv] at eq
  rw [eq] at left
  simp only [div_eq_mul_inv]
  exact rep_unique left right

#print axioms bernoulli_integral
#print axioms faulhaber_mod
end AperyBernoulli

