import AperyTowerPair

namespace AperyTowerPair
open Finset PowerSeries AperyDiagonal AperyExpTransport AperyTowerTransport OeisA363986Part23
open scoped PowerSeries

def kernel (s : Bool) (j l : ℕ) : ℚ := c s j*c s l/j/l
def interiorSum (s : Bool) (P M : ℕ) : ℚ :=
  ∑ j ∈ range M, if P∣j then 0 else kernel s j (M-j)

/-- A complementary block, with both boundary offsets excluded. -/
def blockSum (s : Bool) (P b d : ℕ) : ℚ :=
  ∑ i ∈ range P, if i=0 then 0 else kernel s (P*b+i) (P*d+(P-i))

theorem sum_blocks (s : Bool) (P h : ℕ) :
    interiorSum s P (P*h)=∑ b ∈ range h, blockSum s P b (h-1-b) := by
  rw [interiorSum,AperyLucas.rectangles]
  apply sum_congr rfl
  intro b hb
  have lt := mem_range.mp hb
  apply sum_congr rfl
  intro i hi
  have bound := mem_range.mp hi
  by_cases z : i=0
  · simp [z]
  have nd : ¬P∣P*b+i := fun d => Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero z) bound
    ((Nat.dvd_add_iff_right (dvd_mul_right P b)).mpr d)
  rw [if_neg nd,if_neg z]
  have eqn : P*h=P*b+P*(h-1-b)+P := by
    rw [←Nat.mul_add,←Nat.mul_succ,show (b+(h-1-b)).succ=h by omega]
  congr 1
  omega

private theorem units_range {p : ℕ} [Fact p.Prime] (s : Bool) (M : ℕ) :
    unitSum p s M=interiorSum s p (p*M) := by
  rw [unitSum,pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,interiorSum]
  simp only [unitLog,coeff_mk,dvd_mul_right,if_true,zero_mul,add_zero]
  apply sum_congr rfl
  intro j hj
  by_cases d : p∣j
  · simp [d]
  have le := (mem_range.mp hj).le
  have dl : ¬p∣p*M-j := fun h => d ((Nat.dvd_sub_iff_right le (dvd_mul_right p M)).mp h)
  have zj : j≠0 := fun e => d (e ▸ dvd_zero _)
  have zl : p*M-j≠0 := fun e => dl (e ▸ dvd_zero _)
  simp only [d,dl,if_false,kernel,c,if_neg zj,if_neg zl]
  ring

private theorem filter_partition (f : ℕ → ℚ) {p P : ℕ} (hp : 0<p) (M : ℕ) :
    (∑ i ∈ range (p*M), if p*P∣i then 0 else f i)=
    (∑ i ∈ range (p*M), if p∣i then 0 else f i)+
    ∑ j ∈ range M, if P∣j then 0 else f (p*j) := by
  rw [AperyLucas.rectangles,AperyLucas.rectangles,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  obtain ⟨r,eqp⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  conv_lhs => rw [eqp,sum_range_succ',←eqp]
  conv_rhs => arg 1; rw [eqp,sum_range_succ',←eqp]
  simp only [Nat.add_zero,Nat.mul_dvd_mul_iff_left hp,dvd_mul_right,if_true,add_zero]
  congr 1
  apply sum_congr rfl
  intro i hi
  have nd : ¬p∣p*j+(i+1) := fun h => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i)
    (by have := mem_range.mp hi; omega : i+1<p) ((Nat.dvd_add_iff_right (dvd_mul_right p j)).mpr h)
  rw [if_neg nd,if_neg (fun d => nd (dvd_trans (dvd_mul_right p P) d))]

variable {p : ℕ} [Fact p.Prime]

/-- Written with symmetric denominators, the relative sum over all
admissible indices is exactly a difference of two one-scale kernels. -/
theorem kernel_difference (s : Bool) (a M : ℕ) :
    (p:ℚ)^2*unitSum p s M+multipleSum p a s M =
      (p:ℚ)^2*interiorSum s (p^(a+1)) (p*M)-interiorSum s (p^a) M := by
  rw [units_range,multipleSum,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ]
  simp only [Nat.sub_self,jump,Nat.cast_zero,div_zero,ite_self,add_zero]
  rw [interiorSum,interiorSum,interiorSum,pow_succ' p a,
    filter_partition (fun i => kernel s i (p*M-i)) (Fact.out : p.Prime).pos,mul_add]
  rw [show ∀ x y z : ℚ, x+y-z=x+(y-z) by intros; ring,add_right_inj,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases d : p^a∣j
  · simp [d]
  simp only [if_neg d,jump,kernel,←Nat.mul_sub,Nat.cast_mul]
  have np : (p:ℚ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp [np]
  <;> ring

/-- Exact antidiagonal sum of complementary high/low blocks, modulo the
precision needed for the original diagonal at height a+1. -/
theorem obstruction_blocks (hp : 7≤p) (s : Bool) (a h : ℕ) :
    pDvdRat p (a+3) (2*coeff (p^a*h) (obstruction p (Fact.out : p.Prime).ne_zero s) -
      ∑ b ∈ range h, ((p:ℚ)^2*blockSum s (p^(a+1)) b (h-1-b)-blockSum s (p^a) b (h-1-b))) := by
  have z := bilinear_obstruction hp s (a:=a) (dvd_mul_right (p^a) h)
  rwa [kernel_difference,show p*(p^a*h)=p^(a+1)*h by rw [pow_succ']; ring,
    sum_blocks,sum_blocks,mul_sum,←sum_sub_distrib] at z

#print axioms kernel_difference
#print axioms obstruction_blocks
end AperyTowerPair
