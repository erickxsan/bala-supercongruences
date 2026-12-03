import AperyObstruction

namespace AperyInterior
open AperyVariation PowerSeries
open scoped PowerSeries
variable {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]

noncomputable def shift (j k : ℕ) (Y : F⟦X⟧) : F := if j ≤ k then coeff (k-j) Y else 0

/-- Coefficient equations of orders zero through four after clearing the constant denominator. -/
def jetEquations (p : ℕ) (w : F) : Prop := ∀ m, m+2<p →
  let n : F := m+1
  let β := 11*n*(n+1)+3
  let v := w^2+w^3
  let M := (10*v-10)*(n^2+(n+1)^2)*(n+1)^2+(10-15*v)*n^2*β
  let L := (10-15*v)*n^4-5*(n+1)^4
  let q := n^2*(n+1)^4
  ∃ j₃ k₃ : F, ∀ i < 5,
    q*((n+1)^2*coeff i (Y w (m+2))-β*coeff i (Y w (m+1))-n^2*coeff i (Y w m))+
    j₃*shift 3 i (Y w (m+1))+M*shift 4 i (Y w (m+1))+
    k₃*shift 3 i (Y w m)+L*shift 4 i (Y w m)=0

/-- Every positive integer smaller than the truncation bound is invertible in the coefficient field. -/
def RegularTo (F : Type*) [Field F] (N : ℕ) := ∀ j, 0 < j → j < N → (j:F) ≠ 0

theorem prime_regular : RegularTo F p := fun j hj hj' eq =>
  (Nat.not_dvd_of_pos_of_lt hj hj') ((CharP.cast_eq_zero_iff F p j).mp eq)

private theorem ne_idx {N : ℕ} (reg : RegularTo F N) (m : ℕ) (hm : m+2<N) :
    (m+1:F) ≠ 0 ∧ (m+1:F)+1 ≠ 0 := by
  constructor
  · simpa only [Nat.cast_add,Nat.cast_one] using reg (m+1) (by omega) (by omega)
  · simpa only [Nat.cast_add,Nat.cast_one] using reg (m+1+1) (by omega) hm

theorem valueRec (m : ℕ) : (m+1+1 : F)^2*value F (m+2) =
    (11*(m+1 : F)*(m+1+1)+3)*value F (m+1)+(m+1:F)^2*value F m := by
  have hh := congrArg (Nat.cast : ℕ → F) (AperyReflection.bn_rec m)
  push_cast at hh
  dsimp only [value]
  linear_combination (norm := ring) hh

omit [Fact p.Prime] [CharP F p] in
theorem initial_orders (reg : RegularTo F p) (w : F) (hw : phi w=0) (hyp : jetEquations p w)
    (i : ℕ) (hi : i<p) : coeff 0 (Y w i)=value F i ∧ coeff 1 (Y w i)=0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => simp [value,AperyReflection.BN]
    | 1 =>
      obtain ⟨a,b,_⟩ := initial_coefficients w hw
      exact ⟨a.trans (by norm_num [value,AperyReflection.BN,Finset.sum_range_succ,Nat.choose]),b⟩
    | m+2 =>
      obtain ⟨j,k,H⟩ := hyp m hi
      have h0 := H 0 (by decide)
      have h1 := H 1 (by decide)
      have a := ih m (by omega) (by omega)
      have b := ih (m+1) (by omega) (by omega)
      simp only [shift,show ¬3 ≤ 0 by decide,show ¬4 ≤ 0 by decide,show ¬3 ≤ 1 by decide,show ¬4 ≤ 1 by decide,
        if_false,mul_zero,add_zero,a.1,b.1,a.2,b.2,sub_zero] at h0 h1
      obtain ⟨hn,hp'⟩ := ne_idx reg m hi
      have q : (m+1:F)^2*(m+1+1)^4 ≠ 0 := mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hp')
      have eq0 := (mul_eq_zero.mp h0).resolve_left q
      have eq1 := (mul_eq_zero.mp h1).resolve_left q
      constructor
      · apply mul_left_cancel₀ (pow_ne_zero 2 hp')
        linear_combination eq0 - valueRec (F:=F) m
      · exact (mul_eq_zero.mp eq1).resolve_left (pow_ne_zero 2 hp')

omit [Fact p.Prime] [CharP F p] in
theorem fourth_of_equations_regular (reg : RegularTo F p) (w : F) (hw : phi w=0) (hyp : jetEquations p w) :
    FourthRecurrence w p := by
  intro m hm
  have hmp : m+2<p := by omega
  obtain ⟨j,k,H⟩ := hyp m hmp
  have h := H 4 (by decide)
  have h₁ := initial_orders reg w hw hyp (m+1) (by omega)
  have h₂ := initial_orders reg w hw hyp m (by omega)
  simp only [shift,show 3 ≤ 4 by decide,le_refl,if_true,show 4-3=1 by decide,Nat.sub_self,
    h₁.1,h₁.2,h₂.1,h₂.2,mul_zero,add_zero] at h
  have recB := valueRec (F:=F) m
  let n : F := m+1
  let t : F := n+1
  let v := w^2+w^3
  let T := 11*n*t+3
  have E : n^2*t^4*(t^2*Z w (m+2)-T*Z w (m+1)-n^2*Z w m)+
      ((10*v-10)*(n^2+t^2)*t^2+(10-15*v)*n^2*T)*value F (m+1)+
      ((10-15*v)*n^4-5*t^4)*value F m=0 := h
  change t^2*value F (m+2)=T*value F (m+1)+n^2*value F m at recB
  have idx : (m+2:F)=t := by dsimp [t,n]; ring
  unfold middle
  rw [idx]
  change t^2*Z w (m+2)=T*Z w (m+1)+n^2*Z w m-
    ((10-15*v)*value F (m+2)/t^2+(10*v-10)*(n⁻¹^2+t⁻¹^2)*value F (m+1)-5*value F m/n^2)
  obtain ⟨hn,ht⟩ := ne_idx reg m hmp
  change n≠0 at hn
  change t≠0 at ht
  field_simp [hn,ht]
  apply mul_left_cancel₀ (pow_ne_zero 2 ht)
  linear_combination (norm := ring) E + (10-15*v)*n^2*recB

theorem fourth_of_equations (_hp : 7 ≤ p) (w : F) (hw : phi w=0) (hyp : jetEquations p w) :
    FourthRecurrence w p := fourth_of_equations_regular (prime_regular (p:=p)) w hw hyp

#print axioms fourth_of_equations
end AperyInterior
