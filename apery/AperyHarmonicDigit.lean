import AperyBernoulli

namespace AperyBernoulli
open Finset AperyExpTransport
variable {p : ℕ} [Fact p.Prime]

def doubleSum (p : ℕ) : ℚ := ∑ j ∈ range p, (j:ℚ)⁻¹^2 * ∑ i ∈ range j, (i:ℚ)⁻¹

private theorem mod_inv (p : ℕ) [Fact p.Prime] (hp : 7≤p) (i : ZMod p) : i^(p-2)=i⁻¹ := by
  by_cases hi : i=0
  · simp [hi,show p-2≠0 by omega]
  apply mul_right_cancel₀ hi
  rw [← pow_succ,show p-2+1=p-1 by omega,ZMod.pow_card_sub_one_eq_one hi,inv_mul_cancel₀ hi]

private theorem moment (hp : 7≤p) (e : ℕ) (he : 0<e) (hep : e≤p-1) :
    ∑ j ∈ range p, ((j:ZMod p)⁻¹)^2*(j:ZMod p)^e = if e=2 then -1 else 0 := by
  have hp' := (Fact.out : p.Prime).pos
  conv => lhs; arg 1; rw [← Nat.sub_add_cancel hp']
  rw [sum_range_succ']
  simp only [Nat.cast_zero,inv_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero,Nat.cast_add_one]
  have nz (j : ℕ) (hj : j∈range (p-1)) : (j+1:ZMod p)≠0 := by
    have h := mem_range.mp hj
    have : ((j+1:ℕ):ZMod p)≠0 := fun eq => Nat.not_dvd_of_pos_of_lt (by omega) (by omega : j+1<p)
      ((ZMod.natCast_eq_zero_iff _ _).mp eq)
    simpa using this
  by_cases h1 : e=1
  · subst e; rw [if_neg (by decide)]
    convert AperyResidues.inv_power_sum (p:=p) 1 (by decide) (by omega) using 1
    apply sum_congr rfl; intro j hj; field_simp [nz j hj]
  by_cases h2 : e=2
  · subst e; rw [if_pos rfl]
    calc
      _ = ∑ j ∈ range (p-1), (1:ZMod p) := by
        apply sum_congr rfl; intro j hj; field_simp [nz j hj]
      _ = -1 := by simp [Nat.cast_sub (by omega : 1≤p)]
  rw [if_neg h2]
  have h := (AperyResidues.sum_range_field (fun x : ZMod p => x^(e-2))).trans
    (FiniteField.sum_pow_lt_card_sub_one _ _ (by simp; omega))
  conv at h => lhs; arg 1; rw [← Nat.sub_add_cancel hp']
  rw [sum_range_succ'] at h
  simp only [Nat.cast_zero,zero_pow (by omega : e-2≠0),add_zero,Nat.cast_add_one] at h
  rw [←h]
  apply sum_congr rfl; intro j hj
  rw [show e=(e-2)+2 by omega,pow_add]
  field_simp [nz j hj] <;> simp

private theorem two_choose (p : ℕ) [Fact p.Prime] (hp : 7≤p) :
    ((p-1).choose (p-3):ZMod p)=1 := by
  rw [show p-3=p-1-2 by omega,Nat.choose_symm (by omega : 2≤p-1)]

  have e := Nat.choose_succ_right_eq (p-1) 1
  have eq := congrArg (Nat.cast : ℕ → ZMod p) e
  simp only [Nat.reduceAdd,Nat.choose_one_right,Nat.cast_mul,Nat.cast_sub (by omega : 1≤p-1),
    Nat.cast_sub (by omega : 1≤p),Nat.cast_one,ZMod.natCast_self,Nat.cast_ofNat] at eq
  have nz : (2:ZMod p)≠0 := fun h => Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<p)
    ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  apply mul_right_cancel₀ nz
  linear_combination eq

theorem harmonic_double (hp : 7≤p) : represents p (doubleSum p) (B p (p-3)) := by
  let Ck (k : ℕ) := B p k * ((p-1).choose k:ZMod p) / (p-1:ℕ)
  have repi (i : ℕ) (hi : i<p) : represents p (i:ℚ)⁻¹ (i:ZMod p)⁻¹ := by
    by_cases h : i=0
    · simpa [h] using (rep_zero (p:=p))
    · exact rep_inv i (Nat.not_dvd_of_pos_of_lt (by omega) hi)
  have rr := rep_sum (range p) (fun j hj => rep_mul (rep_mul (repi j (mem_range.mp hj)) (repi j (mem_range.mp hj)))
    (rep_sum (range j) (fun i hi => repi i ((mem_range.mp hi).trans (mem_range.mp hj)))))
  simp only [←pow_two] at rr
  change represents p (doubleSum p) _ at rr
  have f (j : ℕ) : ∑ i ∈ range j, (i:ZMod p)⁻¹ = ∑ k ∈ range (p-1), Ck k*(j:ZMod p)^(p-1-k) := by
    simp_rw [← mod_inv p hp]
    rw [faulhaber_mod hp]
    apply sum_congr rfl; intro k _; dsimp [Ck]; ring
  simp_rw [f,mul_sum] at rr
  rw [sum_comm] at rr
  have inner (k : ℕ) (hk : k∈range (p-1)) :
      (∑ j ∈ range p, ((j:ZMod p)⁻¹)^2*(Ck k*(j:ZMod p)^(p-1-k))) =
        Ck k * (if p-1-k=2 then -1 else 0) := by
    have h := mem_range.mp hk
    rw [← moment hp _ (by omega) (by omega),mul_sum]
    apply sum_congr rfl; intro j _; ring
  have red := sum_congr rfl inner
  rw [red,sum_eq_single (p-3)] at rr
  · have idx : p-1-(p-3)=2 := by omega
    simpa [idx,Ck,two_choose p hp,Nat.cast_sub (by omega : 1≤p),div_eq_mul_inv] using rr
  · intro k hk ne
    simp [show p-1-k ≠ 2 by have := mem_range.mp hk; omega]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

#print axioms harmonic_double
end AperyBernoulli

