import AperyRelativeDigit
import AperyGaussBlocks

namespace AperyBernoulli
open Finset OeisA363986Part23 OMA.S_oeis_a363984 OMA.S_oeis_a363984.Whipple
variable {p : ℕ} [Fact p.Prime]

def prefixRatio (p : ℕ) (x : ℤ) (t j : ℕ) : ℚ := blockProduct p (x+t) j / blockProduct p t j

theorem prefix_step (x : ℤ) (t j : ℕ) :
    prefixRatio p x t (j+1)=(1+(x:ℚ)*p/(p*t+(j+1):ℕ))*prefixRatio p x t j := by
  have nz : blockProduct p (t:ℤ) j≠0 := block_nonzero t j
  have step (z : ℤ) : blockProduct p z (j+1)=blockProduct p z j*(1+(p:ℚ)*z*invAt j) := prod_range_succ ..
  simp only [prefixRatio,step]
  have dn : 1+(p:ℚ)*(t:ℤ)*invAt j≠0 := by dsimp [invAt]; positivity
  dsimp only [invAt]
  push_cast at *
  have dj : (j+1:ℚ)≠0 := by positivity
  have dk : (p:ℚ)*t+(j+1)≠0 := by positivity
  change _= (1+(x:ℚ)*p/(p*t+(j+1)))*(blockProduct p (x+t) j/blockProduct p t j)
  field_simp
  ring

theorem prefix_exact (x : ℤ) (t j : ℕ) : ((P (x*p) (p*t+j):ℤ):ℚ) =
    prefixRatio p x t j*((P (x*p) (p*t):ℤ):ℚ) := by
  induction j with
  | zero => simp [prefixRatio,blockProduct]
  | succ j ih =>
    rw [AperyGauss.step _ _ (by omega),show p*t+(j+1)-1=p*t+j by omega,ih,prefix_step]
    push_cast
    ring

theorem P_scaled_exact (x : ℤ) (k : ℕ) :
    ((P (x*p) (p*k):ℤ):ℚ)=multiplier p x k*((P x k:ℤ):ℚ) ∧
    (0<k → ((P (x*p) (p*k-1):ℤ):ℚ)=multiplier p x k*((P x (k-1):ℤ):ℚ)) := by
  have pp := (Fact.out : p.Prime).pos
  induction k with
  | zero => simp [multiplier,P]
  | succ k ih =>
    have prod : multiplier p x (k+1)=multiplier p x k * prefixRatio p x k (p-1) := prod_range_succ ..
    have prev : ((P (x*p) (p*(k+1)-1):ℤ):ℚ)=multiplier p x (k+1)*((P x k:ℤ):ℚ) := by
      rw [show p*(k+1)-1=p*k+(p-1) by rw [Nat.mul_succ]; omega,prefix_exact,ih.1,prod]; ring
    refine ⟨?_,fun _ => prev⟩
    rw [AperyGauss.step _ _ (Nat.mul_pos pp (by omega)),AperyGauss.step x (k+1) (by omega),prev]
    have pp' : (p:ℚ)≠0 := by positivity
    push_cast
    field_simp

theorem scaled_row_exact (s : Bool) (n k : ℕ) (hn : 0<n) (hk : 0<k) :
    (AperyGauss.row s (p*n) (p*k):ℚ) = multiplier p (-(n:ℤ)) k^2*multiplier p (n:ℤ) k*
    (AperyGauss.row s n k:ℚ) := by
  have pp := (Fact.out : p.Prime).pos
  have rate : ((p*n:ℕ):ℚ)/(p*k:ℕ)=(n:ℚ)/k := by
    have pn : (p:ℚ)≠0 := by positivity
    push_cast; field_simp
  rw [AperyGauss.row_rat s _ _ (Nat.mul_pos pp hn) (Nat.mul_pos pp hk),AperyGauss.row_rat s n k hn hk,rate,
    show ((p*n:ℕ):ℤ)=(n:ℤ)*p by push_cast; ring,← neg_mul,
    (P_scaled_exact (-(n:ℤ)) k).1,(P_scaled_exact (-(n:ℤ)) k).2 hk]
  cases s <;> simp only [Bool.false_eq_true,if_false,if_true,(P_scaled_exact (n:ℤ) k).1,(P_scaled_exact (n:ℤ) k).2 hk] <;> ring

private theorem combine {a b f g : ℚ} (ha : pDvdRat p 4 (a-(1-f))) (hb : pDvdRat p 4 (b-(1-g)))
    (hf : pDvdRat p 3 f) (hg : pDvdRat p 3 g) : pDvdRat p 4 (a*b-(1-(f+g))) := by
  have one : pDvdRat p 0 (1:ℚ) := pDvdRat_of_int_zero p 1
  have uf := pDvdRat_sub one (pDvdRat_mono (by decide : 0≤3) hf)
  have ub : pDvdRat p 0 b := by
    simpa using pDvdRat_add (pDvdRat_mono (by decide : 0≤4) hb) (pDvdRat_sub one (pDvdRat_mono (by decide : 0≤3) hg))
  have x := pDvdRat_mul ha ub
  have y := pDvdRat_mul uf hb
  convert pDvdRat_add (pDvdRat_add x y) (pDvdRat_mono (by decide : 4≤3+3) (pDvdRat_mul hf hg)) using 1 <;> ring

theorem row_multiplier_digit (hp : 7≤p) (n : ℤ) (k : ℕ) :
    pDvdRat p 4 (multiplier p (-n) k^2*multiplier p n k-(1-correction p*n*k*(3*n-k))) := by
  let f (x : ℤ) : ℚ := correction p*x*k*(k+x)
  have hf (x : ℤ) : pDvdRat p 3 (f x) := by
    simpa only [f,Int.cast_mul,Int.cast_add,Int.cast_natCast,mul_assoc] using
      pDvdRat_mul (correction_bound hp) (pDvdRat_of_int_zero p (x*k*(k+x)))
  have minus := multiplier_digit hp (-n) k
  have plus := multiplier_digit hp n k
  have sq := combine minus minus (hf _) (hf _)
  have tot := combine sq plus (pDvdRat_add (hf _) (hf _)) (hf _)
  convert tot using 1
  push_cast; ring

theorem scaled_row_digit (hp : 7≤p) (s : Bool) (n k : ℕ) (hn : 0<n) :
    pDvdRat p 4 ((AperyGauss.row s (p*n) (p*k):ℚ) -
      (1-correction p*n*k*(3*n-k))*(AperyGauss.row s n k:ℚ)) := by
  by_cases hk : k=0
  · simp [hk,AperyGauss.row,pDvdRat_zero]
  have tot := row_multiplier_digit hp (n:ℤ) k
  have h := pDvdRat_mul tot (pDvdRat_of_int_zero p (AperyGauss.row s n k:ℤ))
  convert h using 1
  rw [scaled_row_exact s n k hn (by omega)]
  push_cast
  ring

#print axioms P_scaled_exact
#print axioms scaled_row_digit
end AperyBernoulli

