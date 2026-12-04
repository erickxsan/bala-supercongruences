import AperyTowerPrefactorEval

namespace AperyTowerHarmonic
open Finset AperyLiftLocal OeisA363986Part23
variable {p : ℕ} [Fact p.Prime]

/-- Proper arguments of a pure-power product. The extra index zero
has argument zero, hence contributes the identity factor. -/
def argument (p : ℕ) [Fact p.Prime] (a i : ℕ) : localRat p :=
  if h : 0 < i ∧ i < p^a then
    ⟨(p:ℚ)^a/i,pDvdRat_mono (by decide : 0≤1) (AperyTowerTriangular.proper_argument h.1 h.2)⟩
  else 0

private theorem arg_val (a i : ℕ) (hi : i < p^a) :
    (argument p a i : ℚ)=(p:ℚ)^a/i := by
  by_cases z : i=0
  · simp [z,argument]
  · simp [argument,hi,Nat.pos_of_ne_zero z]

private theorem arg_dvd (a i : ℕ) : (p:localRat p) ∣ argument p a i := by
  by_cases h : 0 < i ∧ i < p^a
  · simpa only [pow_one] using local_dvd (argument p a i) 1 (by
      rw [arg_val a i h.2]
      exact AperyTowerTriangular.proper_argument h.1 h.2)
  · simp [argument,h]

variable {R : Type*} [CommRing R]

def properProduct (f : localRat p →+* R) (a : ℕ) (c : R) :=
  ∏ i ∈ range (p^a), (1+f (argument p a i)*c)

theorem proper_product_residue (f : localRat p →+* R) (a : ℕ) (c : R) :
    (p:R) ∣ properProduct f a c - 1 := by
  have loop (n : ℕ) : (p:R) ∣ (∏ i ∈ range n, (1+f (argument p a i)*c))-1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ]
      obtain ⟨u,hu⟩ := arg_dvd (p:=p) a n
      obtain ⟨v,hv⟩ := ih
      rw [hu,map_mul,map_natCast]
      refine ⟨v+(∏ i ∈ range n, (1+f (argument p a i)*c))*f u*c,?_⟩
      linear_combination hv
  exact loop _

private theorem product_blocks {A : Type*} [CommMonoid A] (F : ℕ → A) (p t : ℕ) :
    (∏ i ∈ range (p*t), F i)=∏ j ∈ range t, ∏ k ∈ range p, F (p*j+k) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ,prod_range_add,prod_range_succ,ih]

theorem product_scale (f : localRat p →+* R) (a : ℕ) (c : R) :
    let m := p^(a+1)
    properProduct f (a+1) c = properProduct f a c *
      ∏ i ∈ range m, (1+f (unitInverse p i)*(m:R)*c) := by
  intro m
  let t := p^a
  have hm : m=p*t := pow_succ' ..
  let high := fun i => 1+f (argument p (a+1) i)*c
  let unit := fun i => 1+f (unitInverse p i)*(m:R)*c
  change (∏ i ∈ range m, high i) = (∏ j ∈ range t, _)*(∏ i ∈ range m, unit i)
  rw [hm,product_blocks,product_blocks,←prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  have jlt := mem_range.mp hj
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
  conv_lhs => rw [hk,prod_range_succ',←hk]
  conv_rhs => arg 2; rw [hk,prod_range_succ',←hk]
  have low : argument p (a+1) (p*j)=argument p a j := by
    apply Subtype.ext
    rw [arg_val _ _ (by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left jlt (Fact.out : p.Prime).pos),
      arg_val _ _ jlt,Nat.cast_mul,pow_succ']
    field_simp [(show (p:ℚ) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
  have mid : high (p*j)=1+f (argument p a j)*c := by simp [high,low]
  have one : unit (p*j)=1 := by simp [unit,unitInverse]
  simp only [Nat.add_zero,mid,one,mul_one]
  rw [mul_comm (∏ i ∈ range k, high (p*j+(i+1)))]
  congr 1
  apply prod_congr rfl
  intro i hi
  have il := mem_range.mp hi
  have pn : ¬p∣p*j+(i+1) := fun h => Nat.not_dvd_of_pos_of_lt
    (by omega : 0 < i+1) (by omega : i+1 < p) ((Nat.dvd_add_iff_right (dvd_mul_right p j)).mpr h)
  have lt : p*j+(i+1) < m := by
    rw [hm]
    calc
      _ < p*j+p := by omega
      _ = p*(j+1) := (Nat.mul_succ ..).symm
      _ ≤ p*t := Nat.mul_le_mul_left _ jlt
  have eqn : argument p (a+1) (p*j+(i+1)) = unitInverse p (p*j+(i+1))*(m:localRat p) := by
    apply Subtype.ext
    rw [arg_val _ _ lt]
    simp [unitInverse,pn,m,div_eq_mul_inv,mul_comm]
  simp [high,unit,eqn]

/-- The scale difference of the actual proper product for a single
linear factor, after evaluating in the coefficient algebra. -/
theorem proper_linear_digit (f : localRat p →+* R) (hp : 7 ≤ p) (a : ℕ)
    (precision : (p:R)^(3*(a+1)+1)=0) (c : R) :
    properProduct f (a+1) c - properProduct f a c =
      f (prefactorDigit hp a)*(c+c^2) := by
  rw [product_scale,unit_product_eval f hp a precision]
  obtain ⟨u,hu⟩ := proper_product_residue f a c
  have z := digit_annihilates_prime f hp a precision
  linear_combination (norm := ring) f (prefactorDigit hp a)*(c+c^2)*hu + u*(c+c^2)*z

/-- The common prefactor coefficient scales exactly by the cube. -/
theorem digit_rescale (hp : 7 ≤ p) (a : ℕ) :
    prefactorDigit hp a=(p:localRat p)^(3*a)*prefactorDigit hp 0 := by
  apply Subtype.ext
  change -((p:ℚ)^_ * units p 2 p)/2 = (p:ℚ)^(3*a)*(-((p:ℚ)^2 * units p 2 p)/2)
  rw [show 2*(a+1)+a = 3*a+2 by omega,pow_add]
  ring

private def DigitLaw (z H L d : R) : Prop :=
  z*H=z ∧ z*L=z ∧ H-L=z*d

private theorem digit_mul {z H L d H' L' d' : R}
    (h : DigitLaw z H L d) (h' : DigitLaw z H' L' d') :
    DigitLaw z (H*H') (L*L') (d+d') := by
  obtain ⟨hH,hL,hd⟩ := h
  obtain ⟨hH',hL',hd'⟩ := h'
  refine ⟨by rw [←mul_assoc,hH,hH'],by rw [←mul_assoc,hL,hL'],?_⟩
  linear_combination (norm := ring) H'*hd+L*hd'+d*hH'+d'*hL

private theorem digit_inverse {z H L d : R} (h : DigitLaw z H L d)
    (uH : IsUnit H) (uL : IsUnit L) : DigitLaw z (Ring.inverse H) (Ring.inverse L) (-d) := by
  obtain ⟨hH,hL,hd⟩ := h
  have iH := Ring.mul_inverse_cancel H uH
  have iL := Ring.mul_inverse_cancel L uL
  have zh : z*Ring.inverse H=z := by linear_combination z*iH-(Ring.inverse H)*hH
  have zl : z*Ring.inverse L=z := by linear_combination z*iL-(Ring.inverse L)*hL
  refine ⟨zh,zl,?_⟩
  apply (uH.mul uL).mul_right_cancel
  linear_combination (norm := ring) L*iH-H*iL-hd+d*L*hH+d*hL

/-- The actual prefactor G of R14, including both denominator factors.
All four products run over the proper arguments. -/
noncomputable def rationalPrefactor (f : localRat p →+* R) (n : ℕ) (a b d e : R) : R :=
  (properProduct f n a * properProduct f n b) *
    Ring.inverse (properProduct f n (a-d) * properProduct f n (b-e))

/-- Scale-independent normalized digit for the rational prefactor in
the terminating sums, in every coefficient algebra at precision pm³. -/
theorem rational_prefactor_digit (f : localRat p →+* R) (hp : 7 ≤ p) (s : ℕ)
    (precision : (p:R)^(3*(s+1)+1)=0) (a b d e : R) :
    let w := fun x : R => x+x^2
    rationalPrefactor f (s+1) a b d e-rationalPrefactor f s a b d e =
      (p:R)^(3*s)*f (prefactorDigit hp 0)*(w a+w b-w (a-d)-w (b-e)) := by
  intro w
  let z := f (prefactorDigit hp s)
  have law (c : R) : DigitLaw z (properProduct f (s+1) c) (properProduct f s c) (w c) := by
    have idn (k : ℕ) : z*properProduct f k c=z := by
      obtain ⟨u,hu⟩ := proper_product_residue f k c
      have hz := digit_annihilates_prime f hp s precision
      linear_combination (norm := ring) z*hu + u*hz
    exact ⟨idn _,idn _,proper_linear_digit f hp s precision c⟩
  have unit (k : ℕ) (c : R) : IsUnit (properProduct f k c) := by
    obtain ⟨u,hu⟩ := proper_product_residue f k c
    have nil : IsNilpotent ((p:R)*u) := ⟨3*(s+1)+1,by rw [mul_pow,precision,zero_mul]⟩
    rw [show properProduct f k c=1+(p:R)*u by linear_combination hu]
    exact nil.isUnit_one_add
  have num := digit_mul (law a) (law b)
  have den := digit_mul (law (a-d)) (law (b-e))
  have inv := digit_inverse den ((unit _ _).mul (unit _ _)) ((unit _ _).mul (unit _ _))
  have res := (digit_mul num inv).2.2
  dsimp only [z] at res
  rw [digit_rescale hp s,map_mul,map_pow,map_natCast] at res
  convert res using 1
  dsimp only [rationalPrefactor]
  ring

#print axioms rational_prefactor_digit
#print axioms product_scale
#print axioms proper_linear_digit
end AperyTowerHarmonic
