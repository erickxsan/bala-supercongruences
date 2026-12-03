import Scale
import AperyInputReduction

namespace AperySigned
open Finset OMA.S_oeis_a363984 OMA.S_oeis_a363984.Whipple OeisA363986Part23 AperyExpTransport

def term (x : ℤ) (k : ℕ) : ℤ := (E x k)^2*P x k
def total (x : ℤ) (n : ℕ) : ℤ := ∑ k ∈ range (n+1), term x k

variable {p : ℕ} [Fact p.Prime]

private theorem P_block (x : ℤ) (hx : (p:ℤ)∣x) (t j : ℕ) (hj : j<p) :
    ((P x (p*t+j) : ℤ) : ZMod p)=P x (p*t) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := congrArg (Int.cast : ℤ → ZMod p) (P_step x (show 0<p*t+j+1 by omega))
    push_cast at h
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr hx,zero_mul] at h
    have hn : (j+1:ZMod p) ≠ 0 := by
      have e : ((j+1:ℕ):ZMod p)≠0 := fun eq =>
        (Nat.not_dvd_of_pos_of_lt (by omega) hj) ((ZMod.natCast_eq_zero_iff _ _).mp eq)
      simpa using e
    simp only [ZMod.natCast_self,zero_mul,zero_add,Nat.add_sub_cancel] at h
    rw [show p*t+(j+1)=p*t+j+1 by omega,sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn),ih (by omega)]

noncomputable def normalized (x : ℤ) (j : ℕ) : ℚ :=
  ((P (-x) (j-1) : ℤ) : ℚ)^2*(P x j : ℤ)/(j:ℚ)^2

theorem normalize (x : ℤ) (j : ℕ) (hj : 0<j) : (term x j : ℚ)=x^2*normalized x j := by
  have hh := congrArg (Int.cast : ℤ → ℚ) (E_mass_identity x hj)
  push_cast at hh
  have hu : (j:ℚ)≠0 := by positivity
  dsimp only [term,normalized]; push_cast
  field_simp
  linear_combination (norm := ring) ((P x j : ℤ):ℚ)*((j:ℚ)*((E x j : ℤ):ℚ)-(x:ℚ)*((P (-x) (j-1) : ℤ):ℚ))*hh

private theorem block_gain (x : ℤ) (hx : (p:ℤ)∣x) (hp : 7≤p) (t : ℕ) :
    pDvdRat p 1 (∑ j ∈ range (p-1), normalized x (p*t+(j+1))) := by
  let v : ZMod p := ((P (-x) (p*t):ℤ) : ZMod p)^2 * (P x (p*t):ℤ)
  have rr (j : ℕ) (hj : j<p-1) : represents p (normalized x (p*t+(j+1))) (v*((j+1:ZMod p)⁻¹)^2) := by
    let k := p*t+(j+1)
    have hk : (k:ZMod p)=(j+1 : ZMod p) := by simp [k]
    have hne : (k : ZMod p)≠0 := by
      rw [hk]
      have h' : ((j+1:ℕ):ZMod p)≠0 := fun eq =>
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : j+1<p)) ((ZMod.natCast_eq_zero_iff _ _).mp eq)
      simpa using h'
    have hn : (((P (-x) (k-1))^2*P x k:ℤ):ZMod p)=v := by
      simp only [k,show p*t+(j+1)-1=p*t+j by omega,Int.cast_mul,Int.cast_pow,
        P_block (-x) (dvd_neg.mpr hx) t j (by omega),P_block x hx t (j+1) (by omega),v]
    refine ⟨(P (-x) (k-1))^2*P x k,k^2,by simpa using pow_ne_zero 2 hne,by simp [normalized,k],?_⟩
    rw [hn,Nat.cast_pow,← hk]; field_simp
  apply rep_to_zero
  have sum := rep_sum (range (p-1)) (fun j hj => rr j (mem_range.mp hj))
  rw [← mul_sum,AperyResidues.inv_power_sum (p:=p) 2 (by decide) (by omega),mul_zero] at sum
  exact sum

theorem scaled_term (hp : 7≤p) (x : ℤ) (v t : ℕ) (hx : (p:ℤ)^v∣x) :
    pDvdRat p (3+3*v) (((term (x*p) (p*t):ℤ):ℚ)-(term x t:ℤ)) := by
  by_cases ht : t=0
  · simp [ht,term,Whipple.E,P,pDvdRat_zero]
  let b := min v (padicValNat p t)
  have hz := (pow_dvd_pow (p:ℤ) (min_le_left v (padicValNat p t))).trans hx
  have hk : p^b∣t := (pow_dvd_pow p (min_le_right v (padicValNat p t))).trans pow_padicValNat_dvd
  have e := E_rel (A:=v) (B:=b) (z:=x) (Fact.out : p.Prime) (by omega) hz hk (Or.inl hx)
  have f := P_rel (A:=v) (B:=b) (z:=x) (Fact.out : p.Prime) (by omega) hz hk (Or.inl hx)
  have mass := pDvdRat_of_int (E x t) (E_mass (Fact.out : p.Prime) (Nat.pos_of_ne_zero ht) hx)
  have small := pDvdRat_mul (pDvdRat_mul mass mass) (pDvdRat_of_int_zero p (P x t))
  have z := ((e.mul e).mul f).diff small
  apply pDvdRat_mono (show 3+3*v ≤ (v-padicValNat p t+(v-padicValNat p t)+0)+(3+v+2*b) by dsimp [b]; omega)
  simpa [term,pow_two,Nat.mul_comm p t] using z

theorem signed_scale (hp : 7≤p) (x : ℤ) (n v : ℕ) (hx : (p:ℤ)^v ∣ x) :
    pDvdRat p (3+2*v) ((total (x*p) (p*n):ℚ) - total x n) := by
  let raw (t : ℕ) := ((term (x*p) (p*t):ℤ):ℚ) - (term x t:ℤ)
  have scaled (t : ℕ) : pDvdRat p (3+2*v) (raw t) :=
    pDvdRat_mono (by omega) (scaled_term hp x v t hx)
  have block (t : ℕ) : pDvdRat p (3+2*v) (∑ j ∈ range (p-1), ((term (x*p) (p*t+(j+1)):ℤ):ℚ)) := by
    have hz : (p:ℤ)^(v+1)∣x*p := by rw [pow_succ]; exact mul_dvd_mul hx dvd_rfl
    have hv := pDvdRat_pow (pDvdRat_of_int (x*p) hz) 2
    have hh := pDvdRat_mul hv (block_gain (x*p) (dvd_mul_left _ _) hp t)
    rw [mul_sum] at hh
    apply pDvdRat_mono (show 3+2*v≤2*(v+1)+1 by omega)
    convert hh using 1
    apply sum_congr rfl; intro j _
    exact normalize (x*p) _ (by omega)
  have sp : ∑ k ∈ range (p*n), ((term (x*p) k:ℤ):ℚ) =
      ∑ t ∈ range n, ((term (x*p) (p*t):ℤ):ℚ) + ∑ t ∈ range n, ∑ j ∈ range (p-1), ((term (x*p) (p*t+(j+1)):ℤ):ℚ) := by
    rw [AperyLucas.rectangles,← sum_add_distrib]
    apply sum_congr rfl; intro t _
    conv => lhs; arg 1; rw [← Nat.sub_add_cancel (show 1≤p by omega)]
    rw [sum_range_succ']; simp [add_comm]
  have hh := pDvdRat_add (pDvdRat_add (pDvdRat_sum (s:=range n) (fun t _ => scaled t)) (scaled n))
    (pDvdRat_sum (s:=range n) (fun t _ => block t))
  convert hh using 1
  simp only [total,Int.cast_sum,Int.cast_add,sum_range_succ,sp,raw,sum_sub_distrib]
  ring

#print axioms signed_scale
end AperySigned
