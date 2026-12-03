import AperyFirstCriterion
import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.Algebra.Ring.GeomSum

namespace AperyExpTransport
open PowerSeries OeisA363986Part23 AperyDiagonal
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime]

private theorem integral_rep {q : ℚ} (h : pDvdRat p 0 q) : ∃ z : ZMod p, represents p q z := by
  obtain ⟨a,b,hb,c,eq⟩ := h
  have hu : (b : ZMod p)≠0 := fun e => (Fact.out : p.Prime).coprime_iff_not_dvd.mp c ((ZMod.natCast_eq_zero_iff _ _).mp e)
  exact ⟨a/b,a,b,hu,by simpa using eq,by simp [hu]⟩

private theorem rep_sub {a b : ℚ} {x y : ZMod p} (h : represents p a x) (g : represents p b y) :
    represents p (a-b) (x-y) := by
  have hn : represents p (-1) (-1) := ⟨-1,1,by simp,by simp,by simp⟩
  simpa [sub_eq_add_neg] using rep_add h (rep_mul hn g)

def repSeries (p : ℕ) [Fact p.Prime] (A : ℚ⟦X⟧) (B : (ZMod p)⟦X⟧) : Prop :=
  ∀ n, represents p (coeff n A) (coeff n B)

private theorem matches_prod {A B : ℚ⟦X⟧} {U V : (ZMod p)⟦X⟧} (ha : repSeries p A U) (hb : repSeries p B V) :
    repSeries p (A*B) (U*V) := by
  intro n
  simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact rep_sum _ (fun i _ => rep_mul (ha i) (hb (n-i)))

private theorem matches_pow {A : ℚ⟦X⟧} {U : (ZMod p)⟦X⟧} (h : repSeries p A U) (j : ℕ) :
    repSeries p (A^j) (U^j) := by
  induction j with
  | zero =>
    intro k
    simp only [pow_zero,coeff_one]
    split_ifs
    · exact ⟨1,1,by simp,by simp,by simp⟩
    · exact rep_zero
  | succ j ih => rw [pow_succ,pow_succ]; exact matches_prod ih h

private theorem frobenius_difference (A : ℚ⟦X⟧) (hA : bounded p 0 A) :
    bounded p 1 (A^p-expand p (Fact.out : p.Prime).ne_zero A) := by
  classical
  choose z hz using fun i => integral_rep (hA i)
  let U := PowerSeries.mk z
  have hu : repSeries p A U := fun i => by simpa only [U,coeff_mk] using hz i
  have hpow : U^p=expand p (Fact.out : p.Prime).ne_zero U := by
    have hh := MvPowerSeries.map_frobenius_expand p (Fact.out : p.Prime).ne_zero (f:=U)
    rw [RingHom.ext_zmod (frobenius (ZMod p) p) (RingHom.id _),MvPowerSeries.map_id] at hh
    exact hh.symm
  have hExp (i : ℕ) : represents p (coeff i (expand p (Fact.out : p.Prime).ne_zero A))
      (coeff i (expand p (Fact.out : p.Prime).ne_zero U)) := by
    by_cases h : p ∣ i
    · obtain ⟨j,rfl⟩ := h; simpa only [coeff_expand_mul] using hu j
    · simp only [coeff_expand_of_not_dvd _ _ _ h]; exact rep_zero
  intro i
  rw [map_sub]
  apply rep_to_zero
  have eq := rep_sub (matches_pow hu p i) (hExp i)
  simpa only [hpow,sub_self] using eq

/-- The coefficient induction in the Dwork integrality criterion. -/
theorem dwork_integral (A K : ℚ⟦X⟧) (h0 : coeff 0 A=1) (hk : bounded p 1 K)
    (hEq : A^p-expand p (Fact.out : p.Prime).ne_zero A=expand p (Fact.out : p.Prime).ne_zero A*K) :
    bounded p 0 A := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · rw [hn,h0]; exact pDvdRat_of_int_zero _ 1
    let B := PowerSeries.mk fun j => if j<n then coeff j A else 0
    have lb (j : ℕ) (hj : j<n) : coeff j B=coeff j A := by simp [B,hj]
    have bn : coeff n B=0 := by simp [B]
    have hB : bounded p 0 B := by
      intro j; by_cases hj : j<n
      · rw [lb j hj]; exact ih j hj
      · simp only [B,coeff_mk,if_neg hj]; exact pDvdRat_zero _ _
    have same (j : ℕ) (hj : j≤n) : coeff j (expand p (Fact.out : p.Prime).ne_zero B)=
        coeff j (expand p (Fact.out : p.Prime).ne_zero A) := by
      by_cases hh : p∣j
      · obtain ⟨t,rfl⟩ := hh
        rw [coeff_expand_mul,coeff_expand_mul]
        apply lb
        by_cases ht : t=0
        · omega
        · have := Nat.mul_le_mul_right t (Fact.out : p.Prime).two_le; omega
      · rw [coeff_expand_of_not_dvd _ _ _ hh,coeff_expand_of_not_dvd _ _ _ hh]
    have expint (j : ℕ) (hj : j≤n) : pDvdRat p 0 (coeff j (expand p (Fact.out : p.Prime).ne_zero A)) := by
      rw [← same j hj]
      by_cases hh : p∣j
      · obtain ⟨t,rfl⟩ := hh; rw [coeff_expand_mul]; exact hB t
      · rw [coeff_expand_of_not_dvd _ _ _ hh]; exact pDvdRat_zero _ _
    have h1 : pDvdRat p 1 (coeff n (A^p-expand p (Fact.out : p.Prime).ne_zero A)) := by
      rw [hEq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      exact pDvdRat_sum (fun i hi => pDvdRat_mul (expint i (by have := Finset.mem_range.mp hi; omega)) (hk (n-i)))
    have h2 := frobenius_difference B hB n
    rw [map_sub] at h1 h2
    rw [same n le_rfl] at h2
    have H := pDvdRat_sub h1 h2
    rw [sub_sub_sub_cancel_right,← map_sub] at H
    let G := ∑ i ∈ Finset.range p, A^i*B^(p-1-i)
    have g0 : coeff 0 G = (p : ℚ) := by
      have a0 : A.constantCoeff=1 := by simpa only [← coeff_zero_eq_constantCoeff_apply] using h0
      have b0 : B.constantCoeff=1 := by rw [← coeff_zero_eq_constantCoeff_apply,lb _ (by omega),h0]
      simp [G,coeff_zero_eq_constantCoeff_apply,a0,b0]
    rw [← geom_sum₂_mul] at H
    change pDvdRat p 1 (coeff n (G*(A-B))) at H
    rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_eq_single n] at H
    · rw [map_sub,bn,sub_zero,Nat.sub_self,g0] at H
      have z := pDvdRat_div_nat (Fact.out : p.Prime) (Fact.out : p.Prime).pos
        (show padicValNat p p ≤ 1 by simp) (by decide : 1≤1) H
      have pn : (p : ℚ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      simpa [pn] using z
    · intro j hj hne
      have hlt : j<n := by have := Finset.mem_range.mp hj; omega
      rw [map_sub,lb _ hlt,sub_self,zero_mul]
    · simp

#print axioms dwork_integral
end AperyExpTransport
