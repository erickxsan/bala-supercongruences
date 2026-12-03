import AperyLiftData
import AperyLiftEvaluation

namespace AperyLiftFactor
open Polynomial Finset AperyLiftLocal AperyLiftData AperyLiftWeights AperyLiftGamma
open AperyBernoulli OeisA363986Part23
variable {p : ℕ} [Fact p.Prime]

noncomputable def gammaLocal (p : ℕ) [Fact p.Prime] : (localRat p)[X] :=
  ∏ i ∈ range (p-1), (1+C (invLocal p i)*X)

theorem map_gamma : (gammaLocal p).map (localRat p).subtype=gammaPoly (p-1) := by
  simp only [gammaLocal,gammaPoly,Polynomial.map_prod,Polynomial.map_add,Polynomial.map_one,
    Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,Subring.subtype_apply]
  apply prod_congr rfl
  intro i hi
  rw [inv_val (by have := mem_range.mp hi; omega)]

theorem coeff_val (k : ℕ) : ((gammaLocal p |>.coeff k):ℚ)=elem (p-1) k := by
  change (localRat p).subtype _=_
  rw [← coeff_map,map_gamma]; rfl

theorem shift_coeff (hp : 7≤p) (k : ℕ) (hk : k<5) :
    reduce ((taylor (p:localRat p) (gammaLocal p)).coeff k)=reduce ((gammaLocal p).coeff k) := by
  rw [←sub_eq_zero,←map_sub,reduce_zero_iff]
  change pDvdRat p 2 ((localRat p).subtype (_-_))
  rw [map_sub,←coeff_map,Polynomial.map_taylor,map_gamma,map_natCast]
  simpa only [Subring.subtype_apply,coeff_val] using shifted_gamma hp hk

private theorem digit_eq (hp : 7≤p) {k : ℕ} (hk : k<5) :
    ((k+1:ℕ):AperyReflection.ModTwo p)*reduce ((gammaLocal p).coeff (k+1)) =
      (-1:AperyReflection.ModTwo p)^k*reduce (Hloc p (k+1)) := by
  have h := elem_digit hp hk
  have z : reduce (((k+1:ℕ):localRat p)*(gammaLocal p).coeff (k+1)-
      (-1:localRat p)^k*Hloc p (k+1))=0 := by
    apply (reduce_zero_iff _).mpr
    change pDvdRat p 2 ((localRat p).subtype (_-_))
    simpa only [map_sub,map_mul,map_pow,map_neg,map_one,map_natCast,Subring.subtype_apply,coeff_val,Hval] using h
  simpa only [map_sub,map_mul,map_pow,map_neg,map_one,map_natCast,sub_eq_zero] using z

noncomputable def predicted (m h g : AperyReflection.ModTwo p) : ℕ → AperyReflection.ModTwo p
  | 0 => 1
  | 2 => -(m*h)
  | 4 => -(m*g)
  | _ => 0

theorem gamma_coeff (hp : 7≤p) (h g : localRat p) (h2 : Hloc p 2=2*p*h)
    (h4 : Hloc p 4=4*p*g) (k : ℕ) (hk : k<5) :
    reduce ((gammaLocal p).coeff k)=predicted (p:AperyReflection.ModTwo p) (reduce h) (reduce g) k := by
  have o1 : reduce (Hloc p 1)=0 := by
    apply (reduce_zero_iff _).mpr; rw [Hval]; exact odd_one hp
  have o3 := third_zero hp
  have z0 : (gammaLocal p).coeff 0=1 := by
    apply Subtype.ext
    rw [coeff_val,elem_zero]; rfl
  interval_cases k
  · rw [z0,map_one]; rfl
  · simpa [predicted,o1] using digit_eq hp (k:=0) (by decide)
  · have eq := digit_eq hp (k:=1) (by decide)
    simp only [Nat.reduceAdd,h2,map_mul,map_natCast,map_ofNat,pow_one] at eq
    apply (AperyReflection.small_unit (p:=p) 2 (by decide) (by omega)).mul_left_cancel
    dsimp only [predicted]
    push_cast at eq ⊢
    linear_combination eq
  · have eq := digit_eq hp (k:=2) (by decide)
    apply (AperyReflection.small_unit (p:=p) 3 (by decide) (by omega)).mul_left_cancel
    simpa [predicted,o3] using eq
  · have eq := digit_eq hp (k:=3) (by decide)
    simp only [Nat.reduceAdd,h4,map_mul,map_natCast,map_ofNat] at eq
    apply (AperyReflection.small_unit (p:=p) 4 (by decide) (by omega)).mul_left_cancel
    dsimp only [predicted]
    push_cast at eq ⊢
    linear_combination (norm := ring) eq

private theorem eval_four {R : Type*} [CommRing R] (P : R[X]) (x : R) (hx : x^5=0) :
    P.eval x=∑ i ∈ range 5, P.coeff i*x^i := by
  rw [eval_eq_sum_range' (n:=5+(P.natDegree+1)) (by omega),sum_range_add]
  simp only [pow_add,hx,zero_mul,mul_zero,sum_const_zero,add_zero]

/-- The normalized factorial product at x and x+p has the same degree-four
formula in every residue algebra, even when (x+p)^5 need not vanish. -/
theorem block_eval {R : Type*} [CommRing R] (f : AperyReflection.ModTwo p →+* R)
    (hp : 7≤p) (h g : localRat p) (h2 : Hloc p 2=2*p*h) (h4 : Hloc p 4=4*p*g)
    (x : R) (hx : x^5=0) :
    let L := f.comp (reduce (p:=p))
    let J := fun i => L (invLocal p i)
    let G := AperyLiftEvaluation.gamma (p:R) (L h) (L g) x
    block J x (p-1)=G ∧ block J (x+p) (p-1)=G := by
  intro L J G
  let P := gammaLocal p
  have val (y : R) : (P.map L).eval y=block J y (p-1) := by
    simp only [P,gammaLocal,Polynomial.map_prod,Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_X,eval_prod,eval_add,eval_one,eval_mul,eval_C,eval_X,block,J,mul_comm]
  have low (k : ℕ) (hk : k<5) : (P.map L).coeff k=f (predicted (p:AperyReflection.ModTwo p) (reduce h) (reduce g) k) := by
    rw [coeff_map]; exact congrArg f (gamma_coeff hp h g h2 h4 k hk)
  have same (k : ℕ) (hk : k<5) :
      ((taylor (p:localRat p) P).map L).coeff k=(P.map L).coeff k := by
    rw [coeff_map,coeff_map]; exact congrArg f (shift_coeff hp k hk)
  have formula : (P.map L).eval x=G := by
    rw [eval_four _ x hx]
    simp only [sum_range_succ,sum_range_zero,zero_add]
    rw [low 0 (by decide),low 1 (by decide),low 2 (by decide),low 3 (by decide),low 4 (by decide)]
    dsimp only [predicted,G,AperyLiftEvaluation.gamma,AperyLiftEvaluation.square,L,RingHom.comp_apply]
    simp only [map_neg,map_one,map_zero,map_mul,map_natCast]; ring
  refine ⟨(val x).symm.trans formula,?_⟩
  rw [←val,←formula]
  have ev : ((taylor (p:localRat p) P).map L).eval x=(P.map L).eval (x+p) := by
    rw [Polynomial.map_taylor,taylor_apply,eval_comp]; simp
  rw [←ev,eval_four _ x hx,eval_four _ x hx]
  exact sum_congr rfl (fun i hi => by rw [same _ (mem_range.mp hi)])

#print axioms block_eval
end AperyLiftFactor
