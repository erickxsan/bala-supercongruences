import AperyTowerPrefixDigit

namespace AperyTowerHarmonic
open Finset Polynomial AperyLiftLocal OeisA363986Part23
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

def unitPrefix (f : localRat p →+* R) (a l : ℕ) (c : R) :=
  ∏ i ∈ range (p*l), (1+f (unitInverse p i)*(p:R)^(a+1)*c)

/-- Evaluation of the weighted coefficient law in an arbitrary coefficient
algebra at precision p m³. The low argument may equal one. -/
theorem weighted_prefix_eval (f : localRat p →+* R) (hp : 7≤p) (a l : ℕ)
    (hl : 0 < l) (le : l≤p^a) (x : localRat p) (hx : (x:ℚ)=(p:ℚ)^a/l)
    (prec : (p:R)^(3*(a+1)+1)=0) (c : R) :
    (f x)^2*(unitPrefix f a l c-1)=f (prefactorDigit hp a)*(c+f x*c^2) := by
  let P := localPoly p (p*l)
  let m : ℕ := p^(a+1)
  let z := prefactorDigit hp a
  have digit (k : ℕ) : (f x)^2*f (P.coeff k)*(m:R)^k =
      if k=0 then (f x)^2 else if k=1 then f z else if k=2 then f z*f x else 0 := by
    let V : localRat p := if k=0 then x^2 else if k=1 then z else if k=2 then z*x else 0
    have h : f (x^2*P.coeff k*(m:localRat p)^k-V)=0 := by
      apply kill f _ _ prec
      change pDvdRat p _ ((x:ℚ)^2*((P.coeff k):ℚ)*(m:ℚ)^k-(V:ℚ))
      have cv := coeff_val (p:=p) (p*l) k
      change ((P.coeff k):ℚ)=_ at cv
      rw [cv,hx]
      have v := weighted_linear_digit hp a l k hl le
      dsimp only at v
      convert v using 1
      dsimp only [V,z,m]
      push_cast
      split_ifs <;> first | omega | (try simp only [Subring.coe_pow,Subring.coe_mul,Subring.coe_zero,hx]) <;> ring
    rw [map_sub,sub_eq_zero] at h
    simp only [map_mul,map_pow,map_natCast] at h
    rw [h]
    dsimp only [V]
    split_ifs <;> simp
  let b := P.natDegree+1
  have ev := eval_eq_sum_range' (p:=P.map f) (n:=3+b)
    (lt_of_le_of_lt natDegree_map_le (by dsimp only [b]; omega)) ((m:R)*c)
  have prod : (P.map f).eval ((m:R)*c)=unitPrefix f a l c := by
    simp [P,m,localPoly,unitPrefix,Polynomial.map_prod,eval_prod,mul_assoc]
  rw [←prod,ev,mul_sub,mul_sum,mul_one]
  have each (k : ℕ) : (f x)^2*((P.map f).coeff k*((m:R)*c)^k) =
      (if k=0 then (f x)^2 else if k=1 then f z else if k=2 then f z*f x else 0)*c^k := by
    rw [←digit,coeff_map,mul_pow]
    ring
  simp_rw [each]
  rw [sum_range_add]
  have rest : (∑ k ∈ range b, (if 3+k=0 then (f x)^2 else if 3+k=1 then f z else if 3+k=2 then f z*f x else 0)*c^(3+k))=0 := by
    apply sum_eq_zero
    intro k _
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),zero_mul]
  rw [rest,add_zero]
  norm_num [sum_range_succ,z]
  ring

private theorem prefix_unit (f : localRat p →+* R) (a l : ℕ) (c : R)
    (prec : (p:R)^(3*(a+1)+1)=0) :
    (p:R)∣unitPrefix f a l c-1 ∧ IsUnit (unitPrefix f a l c) := by
  have H (N : ℕ) : (p:R)∣(∏ i ∈ range N,(1+f (unitInverse p i)*(p:R)^(a+1)*c))-1 := by
    induction N with
    | zero => simp
    | succ N ih =>
      obtain ⟨k,hk⟩ := ih
      rw [prod_range_succ]
      refine ⟨k+(∏ i ∈ range N, (1+f (unitInverse p i)*(p:R)^(a+1)*c))*f (unitInverse p N)*(p:R)^a*c,?_⟩
      linear_combination (norm := ring) hk
  obtain ⟨v,hv⟩ := H (p*l)
  change unitPrefix f a l c-1=(p:R)*v at hv
  refine ⟨⟨v,hv⟩,?_⟩
  have nil : IsNilpotent ((p:R)*v) := ⟨_,by rw [mul_pow,prec,zero_mul]⟩
  rw [show unitPrefix f a l c=1+(p:R)*v by linear_combination hv]
  exact nil.isUnit_one_add

private def Weighted (w z H D : R) : Prop := z*H=z ∧ w*(H-1)=z*D

private theorem weighted_mul {w z A B u v : R} (a : Weighted w z A u) (b : Weighted w z B v) :
    Weighted w z (A*B) (u+v) := by
  obtain ⟨ha,ea⟩ := a
  obtain ⟨hb,eb⟩ := b
  refine ⟨by rw [←mul_assoc,ha,hb],?_⟩
  linear_combination (norm := ring) B*ea+eb+u*hb

private theorem weighted_inv {w z A u : R} (h : Weighted w z A u) (ha : IsUnit A) :
    Weighted w z (Ring.inverse A) (-u) := by
  obtain ⟨eqn,delta⟩ := h
  have inv := Ring.mul_inverse_cancel A ha
  have zi : z*Ring.inverse A=z := by linear_combination z*inv-Ring.inverse A*eqn
  exact ⟨zi,by linear_combination (norm := ring) w*inv-Ring.inverse A*delta-u*zi⟩

noncomputable def rationalPrefix (f : localRat p →+* R) (a l : ℕ) (A B D E : R) :=
  unitPrefix f a l (-1)*unitPrefix f a l (1+A)*unitPrefix f a l (1+B)*
    Ring.inverse (unitPrefix f a l D*unitPrefix f a l E)

/-- The complete rational factor R=(1-y)(1+(1+A)y)(1+(1+B)y)/
((1+Dy)(1+Ey)) in the multiple-index contribution of R13. -/
theorem weighted_rational_prefix (f : localRat p →+* R) (hp : 7≤p) (a l : ℕ)
    (hl : 0 < l) (le : l≤p^a) (x : localRat p) (hx : (x:ℚ)=(p:ℚ)^a/l)
    (prec : (p:R)^(3*(a+1)+1)=0) (A B D E : R) :
    let t := fun c : R => c+f x*c^2
    (f x)^2*(rationalPrefix f a l A B D E-1)=
      f (prefactorDigit hp a)*(t (-1)+t (1+A)+t (1+B)-t D-t E) := by
  intro t
  let z := f (prefactorDigit hp a)
  have law (c : R) : Weighted ((f x)^2) z (unitPrefix f a l c) (t c) := by
    refine ⟨?_,weighted_prefix_eval f hp a l hl le x hx prec c⟩
    obtain ⟨v,hv⟩ := (prefix_unit f a l c prec).1
    have zp := digit_annihilates_prime f hp a prec
    change z*(p:R)=0 at zp
    linear_combination (norm := ring) z*hv+v*zp
  have den := weighted_inv (weighted_mul (law D) (law E))
    (((prefix_unit f a l D prec).2).mul (prefix_unit f a l E prec).2)
  have rhs := (weighted_mul (weighted_mul (weighted_mul (law (-1)) (law (1+A))) (law (1+B))) den).2
  dsimp only [rationalPrefix,z] at rhs ⊢
  linear_combination (norm := ring) rhs

#print axioms weighted_rational_prefix
end AperyTowerHarmonic
