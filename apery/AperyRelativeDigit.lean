import AperyFactorialDigit

namespace AperyBernoulli
open Finset OeisA363986Part23
variable {p : ℕ} [Fact p.Prime]

def correction (p : ℕ) : ℚ := (p:ℚ)^3*bernoulli (p-3)/3
def blockRatio (p : ℕ) (x : ℤ) (t : ℕ) : ℚ :=
  blockProduct p (x+t) (p-1) / blockProduct p (t:ℤ) (p-1)
def multiplier (p : ℕ) (x : ℤ) (k : ℕ) : ℚ := ∏ t ∈ range k, blockRatio p x t

theorem correction_bound (hp : 7≤p) : pDvdRat p 3 (correction p) := by
  have inv := pDvdRat_inv_nat (p:=p) (by decide : 0<3) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  simpa [correction,div_eq_mul_inv] using pDvdRat_mul (pDvdRat_mul (prime_power (p:=p) 3)
    (bernoulli_integral (k:=p-3) (by omega))) inv

theorem block_nonzero (t n : ℕ) : blockProduct p (t:ℤ) n≠0 := by
  unfold blockProduct
  apply prod_ne_zero_iff.mpr
  intro j _
  dsimp [invAt]; positivity

theorem block_inverse (t n : ℕ) (hn : n<p) : pDvdRat p 0 (blockProduct p (t:ℤ) n)⁻¹ := by
  induction n with
  | zero => simpa [blockProduct] using pDvdRat_of_int_zero p 1
  | succ i ih =>
    have hi : ¬p∣p*t+(i+1) := fun h => Nat.not_dvd_of_pos_of_lt (by omega) hn
      ((Nat.dvd_add_iff_right (dvd_mul_right p t)).mpr h)
    have u := pDvdRat_inv_nat (by omega : 0<p*t+(i+1)) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hi)
    rw [blockProduct,prod_range_succ,mul_inv]
    apply pDvdRat_mul (M2:=0) (ih (by omega))
    convert pDvdRat_mul (pDvdRat_of_int_zero p (i+1:ℕ)) u using 1
    dsimp [invAt]; push_cast
    have hj : (i+1:ℚ)≠0 := by positivity
    have ht : (p:ℚ)*t+(i+1)≠0 := by positivity
    field_simp
    ring

private theorem corr_int (hp : 7≤p) (a : ℤ) : pDvdRat p 3 (correction p*a) :=
  pDvdRat_mul (correction_bound hp) (pDvdRat_of_int_zero p a)

theorem ratio_digit (hp : 7≤p) (x : ℤ) (t : ℕ) :
    pDvdRat p 4 (blockRatio p x t-(1-correction p*x*(2*t+x+1))) := by
  let F (y : ℤ) := blockProduct p y (p-1)
  let A := (t:ℤ)
  let f (y : ℤ) := correction p*y*(y+1)
  have est (z : ℤ) : pDvdRat p 4 (F z-(1-f z)) := factorial_block_digit hp z
  have lo (z : ℤ) : pDvdRat p 3 (f z) := by
    simpa only [f,Int.cast_mul,Int.cast_add,Int.cast_one,mul_assoc] using corr_int hp (z*(z+1))
  have f1 : pDvdRat p 3 (F A-1) := by
    convert pDvdRat_sub (pDvdRat_mono (by decide : 3≤4) (est A)) (lo A) using 1 <;> ring
  let h : ℚ := correction p*x*(2*t+x+1)
  have h3 : pDvdRat p 3 h := by
    simpa only [h,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_ofNat,Int.cast_one,mul_assoc] using
      corr_int hp (x*(2*(t:ℤ)+x+1))
  have cross := pDvdRat_mono (by decide : 4≤3+3) (pDvdRat_mul f1 h3)
  have err := pDvdRat_add (pDvdRat_sub (est (x+t)) (est A)) cross
  have inv := block_inverse t (p-1) (by omega : p-1<p)
  convert pDvdRat_mul err inv using 1
  change F (x+t)/F A-(1-h)=_*(F A)⁻¹
  have nz : F A≠0 := block_nonzero t (p-1)
  dsimp only [f,h,A]; push_cast
  field_simp [show F (t:ℤ)≠0 from nz]
  ring

theorem multiplier_digit (hp : 7≤p) (x : ℤ) (k : ℕ) :
    pDvdRat p 4 (multiplier p x k-(1-correction p*x*k*(k+x))) := by
  induction k with
  | zero => simp [multiplier,pDvdRat_zero]
  | succ k ih =>
    let C := correction p
    let f : ℚ := C*x*k*(k+x)
    let g : ℚ := C*x*(2*k+x+1)
    have hf : pDvdRat p 3 f := by
      simpa only [f,C,Int.cast_mul,Int.cast_add,Int.cast_natCast,mul_assoc] using corr_int hp (x*k*(k+x))
    have hg : pDvdRat p 3 g := by
      simpa only [g,C,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_ofNat,Int.cast_one,mul_assoc] using
        corr_int hp (x*(2*(k:ℤ)+x+1))
    have eg := ratio_digit hp x k
    have one := pDvdRat_of_int_zero p 1
    have hF := pDvdRat_sub one (pDvdRat_mono (by decide : 0≤3) hf)
    have ratio : pDvdRat p 0 (blockRatio p x k) := by
      convert pDvdRat_add (pDvdRat_mono (by decide : 0≤4) eg) (pDvdRat_sub one (pDvdRat_mono (by decide : 0≤3) hg)) using 1
      simp only [g,C,Int.cast_one]; ring
    have firstErr := pDvdRat_mul ih ratio
    have secondErr := pDvdRat_mul hF eg
    have err := pDvdRat_add (pDvdRat_add firstErr secondErr)
      (pDvdRat_mono (by decide : 4≤3+3) (pDvdRat_mul hf hg))
    convert err using 1
    rw [show multiplier p x (k+1)=multiplier p x k*blockRatio p x k from prod_range_succ ..]
    dsimp only [f,g,C]; push_cast; ring

#print axioms ratio_digit
#print axioms multiplier_digit
end AperyBernoulli

