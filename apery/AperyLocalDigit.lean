import AperyFourth
import AperyExpTrunc

namespace AperyExpTransport
open OeisA363986Part23 AperyDiagonal AperyCartierDigit PowerSeries
open scoped PowerSeries

variable {p : ℕ} [Fact p.Prime]

/-- Simultaneous representatives in the rational localization and in its residue field. -/
def represents (p : ℕ) [Fact p.Prime] (q : ℚ) (z : ZMod p) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, (b : ZMod p)≠0 ∧ q=(a:ℚ)/b ∧ (a:ZMod p)=z*b

theorem rep_zero : represents p 0 0 := ⟨0,1,by simp,by simp,by simp⟩

theorem rep_add {a b : ℚ} {x y : ZMod p} (h : represents p a x) (g : represents p b y) :
    represents p (a+b) (x+y) := by
  obtain ⟨u,v,hv,rfl,hu⟩ := h
  obtain ⟨s,t,ht,rfl,hs⟩ := g
  have v0 : v≠0 := fun e => hv (by simp [e])
  have t0 : t≠0 := fun e => ht (by simp [e])
  refine ⟨u*t+s*v,v*t,by simpa only [Nat.cast_mul] using mul_ne_zero hv ht,?_,?_⟩
  · push_cast; field_simp
  · push_cast; rw [hu,hs]; ring

theorem rep_mul {a b : ℚ} {x y : ZMod p} (h : represents p a x) (g : represents p b y) :
    represents p (a*b) (x*y) := by
  obtain ⟨u,v,hv,rfl,hu⟩ := h
  obtain ⟨s,t,ht,rfl,hs⟩ := g
  exact ⟨u*s,v*t,by simpa only [Nat.cast_mul] using mul_ne_zero hv ht,
    by push_cast; ring,by push_cast; rw [hu,hs]; ring⟩

theorem rep_sum {ι : Type*} (s : Finset ι) {f : ι → ℚ} {g : ι → ZMod p}
    (h : ∀ i ∈ s, represents p (f i) (g i)) :
    represents p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (rep_zero (p:=p))
  | insert a t ht ih =>
    rw [Finset.sum_insert ht,Finset.sum_insert ht]
    exact rep_add (h a (by simp)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem rep_to_zero {q : ℚ} (h : represents p q 0) : pDvdRat p 1 q := by
  obtain ⟨a,b,hb,rfl,ha⟩ := h
  have hc : p.Coprime b := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (fun e => hb ((ZMod.natCast_eq_zero_iff _ _).mpr e))
  rw [zero_mul,ZMod.intCast_zmod_eq_zero_iff_dvd] at ha
  obtain ⟨c,rfl⟩ := ha
  exact ⟨c,b,Nat.pos_of_ne_zero (fun h => hb (by simp [h])),hc,by push_cast; ring⟩

theorem rep_integral {q : ℚ} {x : ZMod p} (h : represents p q x) : pDvdRat p 0 q := by
  obtain ⟨a,b,hb,rfl,_⟩ := h
  exact ⟨a,b,Nat.pos_of_ne_zero (fun h => hb (by simp [h])),(Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (fun e => hb ((ZMod.natCast_eq_zero_iff _ _).mpr e)),by simp⟩

noncomputable def unitLog (p : ℕ) (s : Bool) : ℚ⟦X⟧ :=
  PowerSeries.mk fun i => if p∣i then 0 else (input s i : ℚ)/i

theorem unitLog_rep (s : Bool) (i : ℕ) : represents p (coeff i (unitLog p s)) (coeff i (logDigit p s)) := by
  simp only [unitLog,logDigit,coeff_mk,digit]
  by_cases h : p ∣ i
  · rw [if_pos h,(ZMod.natCast_eq_zero_iff _ _).mpr h,div_zero]
    exact rep_zero
  · rw [if_neg h]
    have hi : (i : ZMod p) ≠ 0 := fun e => h ((ZMod.natCast_eq_zero_iff _ _).mp e)
    exact ⟨input s i,i,hi,by simp,by simp [hi]⟩

theorem square_local_digit (hp : 7≤p) (s : Bool) (m : ℕ) :
    pDvdRat p 1 (coeff (p*m) (unitLog p s ^ 2)) := by
  apply rep_to_zero
  rw [← AperyInterior.cartier_square_zero hp s m]
  simp only [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply rep_sum
  intro j _
  exact rep_mul (unitLog_rep s j) (unitLog_rep s (p*m-j))

#print axioms square_local_digit
end AperyExpTransport
