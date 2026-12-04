import AperyTowerR13Rational

namespace AperyTowerHarmonic
open Finset AperyLiftLocal AperyTowerTriangular
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

theorem scaleSum_residue (f : localRat p →+* R) (a : ℕ) (ratio test : R → R)
    (r : ∀ x : R,(p:R)∣x → (p:R)∣ratio x-1) (s : ∀ x : R,(p:R)∣x → (p:R)∣test x) :
    (p:R)∣scaleSum f a ratio test-test 1 := by
  let F := fun i => f (scaleArgument p a i)
  let P := fun i => before (fun k => ratio (F k)) i
  have arg (i : ℕ) (h : i < p^a) : (p:R)∣F i := by
    obtain ⟨v,hv⟩ := scaleArgument_dvd h
    exact ⟨f v,by simp only [F,hv,map_mul,map_natCast]⟩
  have pref (i : ℕ) (h : i≤p^a) : (p:R)∣P i-1 := by
    induction i with
    | zero => simp [P,before]
    | succ i ih =>
      obtain ⟨u,hu⟩ := ih (by omega)
      obtain ⟨v,hv⟩ := r (F i) (arg i h)
      refine ⟨u+P i*v,?_⟩
      rw [show P (i+1)=P i*ratio (F i) from prod_range_succ ..]
      linear_combination hu+P i*hv
  change (p:R)∣(∑ i ∈ range (p^a+1),P i*test (F i))-test 1
  rw [sum_range_succ,show F (p^a)=1 from by simp [F,scaleArgument_last],add_sub_assoc,
    show P (p^a)*test 1-test 1=(P (p^a)-1)*test 1 by ring]
  exact dvd_add (dvd_sum fun i hi => dvd_mul_of_dvd_right (s _ (arg i (mem_range.mp hi))) _)
    (dvd_mul_of_dvd_left (pref _ le_rfl) _)

theorem prefactor_residue (f : localRat p →+* R) (a : ℕ) (nil : IsNilpotent (p:R)) (A B D E : R) :
    (p:R)∣rationalPrefactor f a A B D E-1 := by
  let P := properProduct f a
  have pair (u v : R) : (p:R)∣P u*P v-1 := by
    obtain ⟨h,hh⟩ := proper_product_residue f a u
    obtain ⟨k,hk⟩ := proper_product_residue f a v
    exact ⟨h+P u*k,by linear_combination hh+P u*hk⟩
  let Q := P (A-D)*P (B-E)
  obtain ⟨k,hk⟩ := pair (A-D) (B-E)
  change Q-1=(p:R)*k at hk
  have hunit : IsUnit Q := by
    rw [show Q=1+(p:R)*k by linear_combination hk]
    obtain ⟨n,hn⟩ := nil
    exact (show IsNilpotent ((p:R)*k) from ⟨n,by rw [mul_pow,hn,zero_mul]⟩).isUnit_one_add
  have inv := Ring.mul_inverse_cancel Q hunit
  obtain ⟨v,hv⟩ := pair A B
  change (p:R)∣P A*P B*Ring.inverse Q-1
  exact ⟨(v-k)*Ring.inverse Q,by linear_combination (norm := ring) Ring.inverse Q*(hv-hk)+inv⟩

/-- The scale difference of the product of R14 and a triangular sum of R13.
All multiplicands in the first digit are evaluated at the common residue. -/
theorem terminating_product_digit (f : localRat p →+* R) (hp : 7≤p) (a : ℕ)
    (prec : (p:R)^(3*(a+1)+1)=0) (A B D E : R) (ratio test : R → R) (q : R)
    (r : ∀ x : R,(p:R)∣x → (p:R)∣ratio x-1)
    (t : ∀ x : R,(p:R)∣x → (p:R)∣test x)
    (sum_digit : scaleSum f (a+1) ratio test-scaleSum f a ratio test=
      (p:R)^(3*a)*f (prefactorDigit hp 0)*q) :
    let G := fun k => rationalPrefactor f k A B D E
    let S := fun k => scaleSum f k ratio test
    let w := fun x : R => x+x^2
    G (a+1)*(1+S (a+1))-G a*(1+S a)=
      (p:R)^(3*a)*f (prefactorDigit hp 0)*(q+(1+test 1)*(w A+w B-w (A-D)-w (B-E))) := by
  intro G S w
  let z := (p:R)^(3*a)*f (prefactorDigit hp 0)
  let c := w A+w B-w (A-D)-w (B-E)
  have Dg := rational_prefactor_digit f hp a prec A B D E
  change G (a+1)-G a=z*c at Dg
  change S (a+1)-S a=z*q at sum_digit
  have hz := digit_annihilates_prime f hp a prec
  rw [digit_rescale hp a,map_mul,map_pow,map_natCast] at hz
  change z*(p:R)=0 at hz
  obtain ⟨u,hu⟩ := scaleSum_residue f a ratio test r t
  obtain ⟨v,hv⟩ := prefactor_residue f (a+1) ⟨_,prec⟩ A B D E
  change G (a+1)-1=(p:R)*v at hv
  change S a-test 1=(p:R)*u at hu
  change _ = z*(q+(1+test 1)*c)
  linear_combination (norm := ring) G (a+1)*sum_digit+(1+S a)*Dg+
    z*q*hv+z*c*hu+(q*v+c*u)*hz

#print axioms scaleSum_residue
#print axioms terminating_product_digit
end AperyTowerHarmonic

