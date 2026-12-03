import AperyLocalDigit

namespace AperyExpTransport
open PowerSeries AperyDiagonal OeisA363986Part23
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime]

theorem scale_series {a : ℚ} {f : ℚ⟦X⟧} {u v : ℕ} (ha : pDvdRat p u a)
    (hf : bounded p v f) : bounded p (u+v) (C a*f) := by
  intro k; rw [coeff_C_mul]; exact pDvdRat_mul ha (hf k)

theorem bounded_add {a b : ℚ⟦X⟧} {r : ℕ} (ha : bounded p r a) (hb : bounded p r b) :
    bounded p r (a+b) := by intro k; rw [map_add]; exact pDvdRat_add (ha k) (hb k)

theorem relax {f : ℚ⟦X⟧} {u v : ℕ} (huv : u≤v) (h : bounded p v f) :
    bounded p u f := fun k => pDvdRat_mono huv (h k)

theorem on_expanded (hp : p≠0) (M : ℕ) (A B : ℚ⟦X⟧) (r : ℕ) (hA : bounded p 0 A)
    (hB : ∀ j, pDvdRat p r (coeff (p*j) B)) :
    pDvdRat p r (coeff (p*M) (expand p hp A*B)) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply pDvdRat_sum
  intro k hk
  by_cases h : p∣k
  · obtain ⟨j,rfl⟩ := h
    rw [coeff_expand_mul,← Nat.mul_sub]
    simpa only [zero_add] using pDvdRat_mul (hA j) (hB (M-j))
  · rw [coeff_expand_of_not_dvd _ _ _ h,zero_mul]; exact pDvdRat_zero _ _

/-- First-height criterion with the p-integrality and input estimates left explicit.
    It applies directly to coefficients of the original rational exponential. -/
theorem height_one_of_input (hp : 7≤p) (s : Bool) (M : ℕ)
    (hInt : bounded p 0 (series s M))
    (hInput : ∀ k : ℕ, pDvdRat p 3 (((input s (p*k) : ℚ)-input s k)/k)) :
    pDvdRat p 3 (u s (p*M)-u s M) := by
  have pn := (Fact.out : p.Prime).ne_zero
  let d := delta s p M pn
  let L := unitLog p s
  let N : ℚ := p*M
  let T := C N * L
  let G := d-T
  have hM : pDvdRat p 0 (M:ℚ) := pDvdRat_of_int_zero p (M:ℤ)
  have hN : pDvdRat p 1 N := ⟨M,1,by decide,by simp,by simp [N]⟩
  have hL : bounded p 0 L := fun i => rep_integral (unitLog_rep s i)
  have hT : bounded p 1 T := scale_series hN hL
  have ht (j : ℕ) : coeff (p*j) T=0 := by simp [T,L,unitLog]
  have hG : bounded p 3 G := by
    intro k
    by_cases h : p∣k
    · obtain ⟨j,rfl⟩ := h
      change pDvdRat p 3 (coeff _ (d-T))
      rw [map_sub,ht,sub_zero]
      dsimp only [d]
      rw [delta_on_multiples,mul_div_assoc]
      simpa only [zero_add] using pDvdRat_mul hM (hInput j)
    · have hu := delta_on_units s p M k pn h
      have hz : coeff k G=0 := by
        simp only [G,map_sub,d,hu,T,coeff_C_mul,L,unitLog,coeff_mk,if_neg h,N,Nat.cast_mul]
        ring
      rw [hz]; exact pDvdRat_zero _ _
  have hd : bounded p 1 d := by
    have H := bounded_add hT (relax (by decide : 1≤3) hG)
    simpa only [G,add_sub_cancel] using H
  have h0 : d.constantCoeff=0 := by simp [d,delta,exponent]
  have tail := exp_tail hp (by decide : 1≤1) d h0 hd
  have h2 : (2 : ZMod p)≠0 := fun eq => (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<p))
    ((ZMod.natCast_eq_zero_iff 2 p).mp eq)
  have half : pDvdRat p 0 (1/2 : ℚ) := rep_integral (x:= (2:ZMod p)⁻¹)
    (⟨1,2,by simpa using h2,by norm_num,by simp [h2]⟩ : represents p _ _)
  have hrest : bounded p 3 (C (1/2:ℚ)*(G*(d+T))) :=
    scale_series half (product_bound hG (relax (by decide : 0≤1) (bounded_add hd hT)))
  have quadratic (j : ℕ) : pDvdRat p 3 (coeff (p*j) (C (1/2:ℚ)*T^2)) := by
    rw [show T^2=C (N^2)*L^2 by simp [T,mul_pow],coeff_C_mul,coeff_C_mul]
    exact pDvdRat_mul half (pDvdRat_mul (pDvdRat_pow hN 2) (square_local_digit hp s j))
  have hdiff (j : ℕ) : pDvdRat p 3 (coeff (p*j) (E d-1)) := by
    have eqn : E d-1 = E d-(1+d+C (1/2:ℚ)*d^2) + G + T +
      C (1/2:ℚ)*(G*(d+T))+C (1/2:ℚ)*T^2 := by dsimp only [G]; ring
    rw [eqn,map_add,map_add,map_add,map_add,ht,add_zero]
    exact pDvdRat_add (pDvdRat_add (pDvdRat_add (tail _) (hG _)) (hrest _)) (quadratic j)
  rw [diagonal_difference s p M pn]
  exact on_expanded pn M _ _ _ hInt hdiff

#print axioms height_one_of_input
end AperyExpTransport
