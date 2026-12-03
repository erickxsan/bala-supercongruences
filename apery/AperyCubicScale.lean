import D
import AperySignedScale

namespace AperySigned
open Finset OMA.S_oeis_a363984 OMA.S_oeis_a363984.Whipple OeisA363986Part23

variable {p : ℕ} [Fact p.Prime]

theorem unit_terms {d N : ℕ} (hp : 7≤p) (hd : 1≤d) (x : ℤ)
    (hx : (p:ℤ)^d∣x) (hN : p^d∣N) :
    pDvdRat p (3*d) (∑ k ∈ (range N).filter (fun k => ¬p∣k), (term x k:ℚ)) := by
  let W (k : ℕ) := P (-x) (k-1)^2*P x k
  have h := frac_unit_cancel (Fact.out : p.Prime) (by omega) hd hN W id
    (fun _ _ hu => ⟨hu,by simp⟩) (by
      intro t _ ht L i j _ _ hi hj
      have a : Interior (p^t) (L/2) i := A363983.half_to_block hi.1 hi.2
      have b : Interior (p^t) (L/2) j := A363983.half_to_block hj.1 hj.2
      have f := P_variation (Fact.out : p.Prime) ht (dvd_neg.mpr hx) (by decide : 1≤1) a b
      have g := P_variation (Fact.out : p.Prime) ht hx (by decide : 0≤1) a b
      simpa [W] using (f.pow 2).mul g)
  have hsum := pDvdRat_mul (pDvdRat_pow (pDvdRat_of_int x hx) 2) h
  rw [mul_sum] at hsum
  rw [show 3*d=2*d+d by omega]
  convert hsum using 1
  apply sum_congr rfl
  intro k hk
  have nz : 0<k := Nat.pos_of_ne_zero (fun e => (mem_filter.mp hk).2 (e ▸ dvd_zero _))
  rw [normalize x k nz]
  simp [normalized,W,pow_two]

theorem cubic_scale (hp : 7≤p) (x : ℤ) (n v : ℕ) (hx : (p:ℤ)^v∣x) (hn : p^v∣n) :
    pDvdRat p (3+3*v) ((total (x*p) (p*n):ℚ) - total x n) := by
  let f (k : ℕ) := (term (x*p) k:ℚ)
  let g (k : ℕ) := (term x k:ℚ)
  have hz : (p:ℤ)^(v+1)∣x*p := by rw [pow_succ]; exact mul_dvd_mul hx dvd_rfl
  have hN : p^(v+1)∣p*n := by rw [pow_succ']; exact Nat.mul_dvd_mul_left p hn
  have units := unit_terms hp (by omega : 1≤v+1) (x*p) hz hN
  rw [show 3*(v+1)=3+3*v by omega] at units
  have mult (k : ℕ) : pDvdRat p (3+3*v) (f (p*k)-g k) := scaled_term hp x v k hx
  have only : ∑ k ∈ (range (p*n)).filter (fun k => p∣k), f k = ∑ t ∈ range n, f (p*t) := by
    rw [sum_filter,AperyLucas.rectangles]
    apply sum_congr rfl
    intro t _
    rw [sum_eq_single 0]
    · simp
    · intro j hj ne
      rw [if_neg]
      exact fun e => (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ne) (mem_range.mp hj))
        ((Nat.dvd_add_iff_right (dvd_mul_right p t)).mpr e)
    · simp [(Fact.out : p.Prime).pos]
  have partition := sum_filter_add_sum_filter_not (range (p*n)) (fun k => p∣k) f
  rw [only] at partition
  have all := pDvdRat_add (pDvdRat_add (pDvdRat_sum (s:=range n) (fun j _ => mult j)) (mult n)) units
  convert all using 1
  change ((∑ k ∈ range (p*n+1),term (x*p) k : ℤ):ℚ)-((∑ k ∈ range (n+1),term x k : ℤ):ℚ)=_
  rw [Int.cast_sum,Int.cast_sum]
  change (∑ k ∈ range (p*n+1), f k)-(∑ k ∈ range (n+1),g k)=_
  rw [sum_range_succ,sum_range_succ,← partition,sum_sub_distrib]
  ring

#print axioms cubic_scale
end AperySigned

