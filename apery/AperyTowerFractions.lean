import AperyTowerPromotion
import AperyTowerFirstMatrix
import AperyTowerRecursion

namespace AperyTowerMatrix
open Matrix Polynomial OeisA363986Part23
namespace Fractions

abbrev M (K : Type*) := Matrix (Fin 2) (Fin 2) K
noncomputable def ev (n : ℕ) : ℤ[X] →+* ℚ := (Int.castRingHom ℚ).comp (evalRingHom (n:ℤ))

def Regular (p : ℕ) (q : ℤ[X]) : Prop :=
  ∀ n, ev n q ≠ 0 ∧ pDvdRat p 0 (ev n q)⁻¹

def IntegralRep (p : ℕ) (A : ℕ → M ℚ) : Prop :=
  ∃ q : ℤ[X], Regular p q ∧ ∃ P : M ℤ[X], ∀ n, ev n q • A n=(ev n).mapMatrix P

private theorem reg_one (p : ℕ) : Regular p 1 := by
  intro n
  simpa using And.intro (one_ne_zero : (1:ℚ)≠0) (pDvdRat_of_int_zero p 1)

theorem reg_mul {p : ℕ} {q r : ℤ[X]} (hq : Regular p q) (hr : Regular p r) :
    Regular p (q*r) := by
  intro n
  rw [map_mul,_root_.mul_inv_rev]
  exact ⟨mul_ne_zero (hq n).1 (hr n).1,pDvdRat_mul (hr n).2 (hq n).2⟩

theorem polynomial (p : ℕ) (P : M ℤ[X]) : IntegralRep p (fun n => (ev n).mapMatrix P) :=
  ⟨1,reg_one _,P,fun n => by rw [map_one,one_smul]⟩

private theorem eval_smul (n : ℕ) (q : ℤ[X]) (P : M ℤ[X]) :
    (ev n).mapMatrix (q • P) = ev n q • (ev n).mapMatrix P := by
  apply Matrix.ext
  intro i j
  exact map_mul (ev n) q (P i j)

theorem add {p : ℕ} {A B : ℕ → M ℚ} (a : IntegralRep p A) (b : IntegralRep p B) :
    IntegralRep p (fun n => A n + B n) := by
  obtain ⟨q,hq,P,hP⟩ := a
  obtain ⟨r,hr,Q,hQ⟩ := b
  refine ⟨q*r,reg_mul hq hr,r • P+q • Q,?_⟩
  intro n
  rw [map_mul,smul_add,map_add,eval_smul,eval_smul,←hP,←hQ,smul_smul,smul_smul,mul_comm (ev n r)]

theorem mul {p : ℕ} {A B : ℕ → M ℚ} (a : IntegralRep p A) (b : IntegralRep p B) :
    IntegralRep p (fun n => A n*B n) := by
  obtain ⟨q,hq,P,hP⟩ := a
  obtain ⟨r,hr,Q,hQ⟩ := b
  refine ⟨q*r,reg_mul hq hr,P*Q,?_⟩
  intro n
  rw [map_mul,map_mul,←hP,←hQ,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm]

noncomputable def substNat (k j : ℕ) : ℤ[X] →+* ℤ[X] := eval₂RingHom C ((k:ℤ[X])*X+(j:ℤ[X]))

theorem ev_subst (n k j : ℕ) (P : ℤ[X]) : ev n (substNat k j P)=ev (k*n+j) P := by
  have h : (ev n).comp (substNat k j)=ev (k*n+j) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [ev,substNat]
    · simp [ev,substNat]
  exact DFunLike.congr_fun h P

theorem subst {p : ℕ} {A : ℕ → M ℚ} (h : IntegralRep p A) (k j : ℕ) :
    IntegralRep p (fun n => A (k*n+j)) := by
  obtain ⟨q,hq,P,hP⟩ := h
  refine ⟨substNat k j q,fun n => by rw [ev_subst]; exact hq _,(substNat k j).mapMatrix P,?_⟩
  intro n
  rw [ev_subst,hP]
  apply Matrix.ext
  intro i l
  exact (ev_subst n k j (P i l)).symm

theorem entry_integral {p : ℕ} {A : ℕ → M ℚ} (h : IntegralRep p A) (n : ℕ) (i j : Fin 2) :
    pDvdRat p 0 (A n i j) := by
  obtain ⟨q,hq,P,hP⟩ := h
  have eqn := congrArg (fun B : M ℚ => B i j) (hP n)
  change ev n q * A n i j=ev n (P i j) at eqn
  have z := pDvdRat_mul (hq n).2 (pDvdRat_of_int_zero p ((P i j).eval (n:ℤ)))
  change pDvdRat p 0 ((ev n q)⁻¹ * ev n (P i j)) at z
  rwa [←eqn,inv_mul_cancel_left₀ (hq n).1] at z

theorem scale {p : ℕ} {A : ℕ → M ℚ} (h : IntegralRep p A) (v : ℤ) :
    IntegralRep p (fun n => (v:ℚ) • A n) := by
  obtain ⟨q,hq,P,hP⟩ := h
  refine ⟨q,hq,(v:ℤ[X]) • P,?_⟩
  intro n
  rw [eval_smul,map_intCast,←hP,smul_smul,smul_smul,mul_comm]

theorem quotient {p : ℕ} {q : ℤ[X]} (h : Regular p q) (P : M ℤ[X]) :
    IntegralRep p (fun n => (ev n q)⁻¹ • (ev n).mapMatrix P) :=
  ⟨q,h,P,fun n => by rw [smul_smul,mul_inv_cancel₀ (h n).1,one_smul]⟩

def product (A : ℕ → M ℚ) (x : ℕ) : ℕ → M ℚ
  | 0 => 1
  | m+1 => A (x+m)*product A x m

theorem product_rep {p : ℕ} {A : ℕ → M ℚ} (h : IntegralRep p A) (m : ℕ) :
    IntegralRep p (fun x => product A x m) := by
  induction m with
  | zero => simpa [product] using polynomial p (1:M ℤ[X])
  | succ m ih => simpa only [product,one_mul] using mul (subst h 1 m) ih

/-- The quotient of the product difference by c is represented
integrally in the child variable, before specializing that variable
to a multiple of p. -/
theorem telescope {p : ℕ} {A B E : ℕ → M ℚ} (hA : IntegralRep p A) (hB : IntegralRep p B)
    (hE : IntegralRep p E) (c : ℚ) (diff : ∀ n, A n-B n=c • E n) (m : ℕ) :
    ∃ F : ℕ → M ℚ, IntegralRep p F ∧ ∀ x, product A x m-product B x m=c • F x := by
  induction m with
  | zero =>
    exact ⟨fun _ => 0,by simpa using polynomial p (0:M ℤ[X]),by simp [product]⟩
  | succ m ih =>
    obtain ⟨F,hF,h⟩ := ih
    refine ⟨fun x => A (x+m)*F x+E (x+m)*product B x m,?_,?_⟩
    · simpa only [one_mul] using add (mul (subst hA 1 m) hF) (mul (subst hE 1 m) (product_rep hB m))
    · intro x
      rw [product,product,smul_add,←Matrix.mul_smul,←Matrix.smul_mul,←h,←diff]
      noncomm_ring

#print axioms telescope
end Fractions
end AperyTowerMatrix
