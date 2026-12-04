import AperyTowerDigitPrefix
import AperyTowerSubdivision

namespace AperyTowerMatrix
open Matrix Finset Fractions AperyTowerPair AperyDiagonal OeisA363986Part23

def inputRow (s : Bool) : Fin 2 → ℚ :=
  if s then ![(1:ℚ)/5,2/5] else ![(2:ℚ)/5,-1/5]

private theorem inputRow_dot (s : Bool) (n : ℕ) (hn : 0 < n) :
    dotProduct (inputRow s) (orbit n)=c s n := by
  have v := AperyInputs.linear_input (n-1) s
  rw [Nat.sub_add_cancel hn] at v
  have bn (i : ℕ) : AperyInputs.B i=(AperyReflection.BN i:ℚ) := by simp [AperyInputs.B,AperyReflection.BN]
  cases s <;> simp [c,hn.ne',inputRow,orbit,dotProduct,Fin.sum_univ_two,bn] at v ⊢ <;> linarith

def form (A : M ℚ) (v w : Fin 2 → ℚ) := dotProduct v (A.mulVec w)

private theorem form_sandwich (A B C : M ℚ) (v w : Fin 2 → ℚ) :
    form (A.transpose*B*C) v w=form B (A.mulVec v) (C.mulVec w) := by
  dsimp only [form]
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

private theorem form_sum {ι : Type*} (S : Finset ι) (A : ι → M ℚ) (v w : Fin 2 → ℚ) :
    form (∑ i ∈ S,A i) v w=∑ i ∈ S,form (A i) v w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [form]
  | insert x S hx ih =>
    simp only [sum_insert hx,form,add_mulVec,dotProduct_add] at ih ⊢
    rw [ih]

private theorem form_scale (k : ℚ) (A : M ℚ) (v w : Fin 2 → ℚ) :
    form (k • A) v w=k*form A v w := by rw [form,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]; rfl

private theorem prefix_orbit {p : ℕ} [Fact p.Prime] (a b j : ℕ) :
    (digitPrefix p a b j).mulVec (orbit (p^a*(p*b)))=orbit (p^a*(p*b+j)) := by
  induction j with
  | zero => simp [digitPrefix]
  | succ j ih =>
    rw [digitPrefix,←mulVec_mulVec,ih,digitStep,smul_mulVec]
    have adj := normalized_orbit (p*b+j) (p^a-1)
    rw [Nat.sub_add_cancel (pow_pos (Fact.out : p.Prime).pos a)] at adj
    rw [transfer,adj,smul_smul]
    push_cast
    rw [inv_pow,inv_mul_cancel₀ (by positivity),one_smul,Nat.add_assoc]

noncomputable def boundaryMatrix (s : Bool) (p a b d i : ℕ) : M ℚ :=
  if i=0 then 0 else
  ((((p*b+i:ℕ):ℚ)*((p*d+(p-i):ℕ):ℚ))⁻¹) •
    ((digitPrefix p a b i).transpose*vecMulVec (inputRow s) (inputRow s)*digitPrefix p a d (p-i))

/-- The bilinear form at a node multiplied by the square of its length.
Each recursive subdivision has the same exterior factor p². -/
noncomputable def tree (s : Bool) (p : ℕ) : ℕ → ℕ → ℕ → M ℚ
  | 0,_,_ => 0
  | a+1,b,d => (p:ℚ)^2 • ∑ i ∈ range p,
      ((digitPrefix p a b i).transpose*tree s p a (p*b+i) (p*d+(p-1-i))*
          digitPrefix p a d (p-1-i)+boundaryMatrix s p a b d i)

/-- Bilinear tree evaluated at genuine Apéry vectors, including the
initial vector at zero, recovers the complementary block exactly. -/
theorem tree_orbit {p : ℕ} [Fact p.Prime] (s : Bool) (a b d : ℕ) :
    form (tree s p a b d) (orbit (p^a*b)) (orbit (p^a*d)) =
      (p:ℚ)^(2*a)*blockSum s (p^a) b d := by
  induction a generalizing b d with
  | zero => simp [form,tree,blockSum]
  | succ a ih =>
    rw [tree,form_scale,form_sum,pow_succ p a,block_subdivision _ _ _ _ _ (pow_pos (Fact.out : p.Prime).pos _)]
    rw [show 2*(a+1)=2+2*a by omega,pow_add (p:ℚ) 2 (2*a),mul_assoc ((p:ℚ)^2)]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have il := mem_range.mp hi
    have pp := (Fact.out : p.Prime).pos
    rw [show ∀ (A B : M ℚ) v w, form (A+B) v w=form A v w+form B v w by
      intros; simp only [form,add_mulVec,dotProduct_add],form_sandwich,Nat.mul_assoc,Nat.mul_assoc,
      prefix_orbit,prefix_orbit,ih,mul_add]
    congr 1
    by_cases zi : i=0
    · simp [zi,boundaryMatrix,form,AperyTowerPair.edge]
    · have jpos : 0 < p^a*(p*b+i) := Nat.mul_pos (pow_pos pp _) (by omega)
      have lpos : 0 < p^a*(p*d+(p-i)) := Nat.mul_pos (pow_pos pp _) (by omega)
      rw [boundaryMatrix,if_neg zi,form_scale,form_sandwich,prefix_orbit,prefix_orbit]
      have outer (v w : Fin 2 → ℚ) : form (vecMulVec (inputRow s) (inputRow s)) v w =
          dotProduct (inputRow s) v * dotProduct (inputRow s) w := by
        simp [form,vecMulVec,mulVec,dotProduct,Fin.sum_univ_two]
        ring
      rw [outer,inputRow_dot _ _ jpos,inputRow_dot _ _ lpos]
      simp only [AperyTowerPair.edge,if_neg zi,kernel,Nat.cast_mul,Nat.cast_pow,pow_mul]
      have nz : (p:ℚ)≠0 := by exact_mod_cast pp.ne'
      field_simp [nz]
      <;> ring

#print axioms tree_orbit
end AperyTowerMatrix
