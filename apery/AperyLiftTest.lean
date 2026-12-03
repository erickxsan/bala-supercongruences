import AperyLiftCriterion

namespace AperyLogBlocks
open Finset AperyBernoulli AperyReflection AperyDiagonal OeisA363986Part23
variable {p : ℕ} [Fact p.Prime]

def partialSum (k : ℕ) : ℚ := ∑ i ∈ range k, ((2*numerator i+5:ℤ):ℚ)*(((i+1:ℕ):ℚ)⁻¹)^2

theorem height_two_test (hp : 7≤p) (h : pDvdRat p 2 (partialSum (p-1))) (s : Bool) (n : ℕ) :
    (p:ℤ)^6 ∣ (u s (n*p^2)).num-(u s (n*p)).num := by
  apply height_two_dvd_of_lift hp _ s n
  have split : partialSum (p-1)=2*liftedT p+5*powerSum 2 (p-1) := by
    simp only [partialSum,liftedT,powerSum,invAt,mul_sum,←sum_add_distrib]
    apply sum_congr rfl; intro i _; push_cast; ring
  rw [split] at h
  have inv := pDvdRat_inv_nat (p:=p) (by decide : 0<2) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have res := pDvdRat_mul inv (pDvdRat_sub (pDvdRat_mul (pDvdRat_of_int_zero p 3) h)
    (pDvdRat_mul (pDvdRat_of_int_zero p 5) (inverse_square_bernoulli hp)))
  convert res using 1; push_cast; ring

structure Prefix where
  prev : ℕ
  next : ℕ
  factorialSq : ℕ
  acc : ℤ
  deriving DecidableEq

def liftPrefix : ℕ → Prefix
  | 0 => ⟨1,3,1,0⟩
  | k+1 =>
    let f := liftPrefix k
    let x := k+1
    let y := k+2
    let v := (-1:ℤ)^x*(2*(f.next:ℤ)^2+3*(f.next:ℤ)*f.prev-2*(f.prev:ℤ)^2)
    ⟨f.next,((11*x*y+3)*f.next+x^2*f.prev)/y^2, x^2*f.factorialSq,
      (x:ℤ)^2*f.acc+(f.factorialSq:ℤ)*(2*v+5)⟩

theorem prefix_spec (k : ℕ) :
    (liftPrefix k).prev=BN k ∧ (liftPrefix k).next=BN (k+1) ∧
    (liftPrefix k).factorialSq=k.factorial^2 ∧
    ((liftPrefix k).acc:ℚ)=(k.factorial:ℚ)^2*partialSum k := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    obtain ⟨a,b,c,d⟩ := ih
    have recurrence := bilateral_rec (k:ℤ)
    have e : (k+2)^2*BN (k+2)=(11*(k+1)*(k+2)+3)*BN (k+1)+(k+1)^2*BN k := by
      change (k+2:ℤ)^2*BN (k+2)=(11*(k+1:ℤ)*(k+2)+3)*BN (k+1)+(k+1:ℤ)^2*BN k at recurrence
      exact_mod_cast recurrence
    refine ⟨b,?_,?_,?_⟩
    · simp only [liftPrefix,a,b,←e,Nat.mul_div_cancel_left _ (by positivity : 0<(k+2)^2)]
    · simp only [liftPrefix,c,Nat.factorial_succ,mul_pow]
    · simp only [liftPrefix,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,a,b,c,d,Nat.factorial_succ,Nat.cast_mul]
      rw [show partialSum (k+1)=partialSum k+((2*numerator k+5:ℤ):ℚ)*(((k+1:ℕ):ℚ)⁻¹)^2 from sum_range_succ ..]
      dsimp only [numerator]; push_cast
      field_simp

theorem height_two_of_prefix (hp : 7≤p) (h : (p:ℤ)^2 ∣ (liftPrefix (p-1)).acc) (s : Bool) (n : ℕ) :
    (p:ℤ)^6 ∣ (u s (n*p^2)).num-(u s (n*p)).num := by
  apply height_two_test hp _ s n
  have hf := (Fact.out : p.Prime).coprime_factorial_of_lt (show p-1<p by omega)
  have hh := pDvdRat_mul (pDvdRat_of_int _ h) (pDvdRat_pow (pDvdRat_inv_nat (Nat.factorial_pos _) hf) 2)
  rw [(prefix_spec _).2.2.2] at hh
  convert hh using 1
  have nz : (((p-1).factorial:ℕ):ℚ)≠0 := by positivity
  field_simp

#print axioms prefix_spec
#print axioms height_two_of_prefix
end AperyLogBlocks

