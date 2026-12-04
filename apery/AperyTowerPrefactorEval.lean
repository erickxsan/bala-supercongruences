import AperyTowerPrefactor
import AperyLiftLocal

namespace AperyTowerHarmonic
open Finset Polynomial AperyLiftLocal AperyBernoulli AperyExpTransport OeisA363986Part23

variable {p : ℕ} [Fact p.Prime]

def unitInverse (p : ℕ) [Fact p.Prime] (i : ℕ) : localRat p :=
  if h : p ∣ i then 0 else ⟨(i:ℚ)⁻¹,rep_integral (rep_inv i h)⟩

private theorem inv_val (i : ℕ) : (unitInverse p i : ℚ) = term p 1 i := by
  by_cases h : p∣i <;> simp [unitInverse,term,h]

noncomputable def localPoly (p : ℕ) [Fact p.Prime] (N : ℕ) : (localRat p)[X] :=
  ∏ i ∈ range N, (1+C (unitInverse p i)*X)

theorem coeff_val (N k : ℕ) :
    ((localPoly p N).coeff k : ℚ) = (unitPoly p N).coeff k := by
  have h : (localPoly p N).map (localRat p).subtype = unitPoly p N := by
    simp [localPoly,unitPoly,Polynomial.map_prod,inv_val]
  simpa using congrArg (fun P : ℚ[X] => P.coeff k) h

omit [Fact p.Prime] in
theorem local_dvd (x : localRat p) (k : ℕ) (hx : pDvdRat p k (x:ℚ)) :
    (p:localRat p)^k ∣ x := by
  obtain ⟨a,b,hb,hcop,eqn⟩ := hx
  let u : localRat p := ⟨(a:ℚ)/b, a,b,hb,hcop,by simp⟩
  refine ⟨u,Subtype.ext ?_⟩
  change (x:ℚ) = (p:ℚ)^k*((a:ℚ)/b)
  rw [eqn]; ring

omit [Fact p.Prime] in
theorem kill {R : Type*} [CommRing R] (f : localRat p →+* R)
    (x : localRat p) (k : ℕ) (hk : (p:R)^k=0) (hx : pDvdRat p k (x:ℚ)) : f x=0 := by
  obtain ⟨u,eq⟩ := local_dvd x k hx
  rw [eq,map_mul,map_pow,map_natCast,hk,zero_mul]

private theorem digit_bound (hp : 7 ≤ p) (a : ℕ) :
    pDvdRat p (3*(a+1)) ( -((p:ℚ)^(2*(a+1)+a)*units p 2 p)/2) := by
  have H := units_vanish (p:=p) 2 p (by decide) (by omega) (dvd_refl _)
  have half := pDvdRat_inv_nat (p:=p) (by decide : 0<2)
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have q := pDvdRat_mul (pDvdRat_neg (pDvdRat_mul (prime_power (p:=p) (2*(a+1)+a)) H)) half
  simpa only [div_eq_mul_inv,Nat.cast_ofNat] using pDvdRat_mono (by omega : 3*(a+1) ≤ _) q

/-- Integral common coefficient of the two nonconstant monomials. -/
def prefactorDigit (hp : 7 ≤ p) (a : ℕ) : localRat p :=
  ⟨-((p:ℚ)^(2*(a+1)+a)*units p 2 p)/2,pDvdRat_mono (Nat.zero_le _) (digit_bound hp a)⟩

theorem digit_annihilates_prime {R : Type*} [CommRing R] (f : localRat p →+* R) (hp : 7 ≤ p)
    (a : ℕ) (precision : (p:R)^(3*(a+1)+1)=0) : f (prefactorDigit hp a)*(p:R)=0 := by
  obtain ⟨u,h⟩ := local_dvd (prefactorDigit hp a) _ (digit_bound hp a)
  rw [h,map_mul,map_pow,map_natCast,mul_right_comm,←pow_succ,precision,zero_mul]

/-- R14 for a linear factor, evaluated in any integral coefficient
algebra at the required finite precision, including cyclotomic jets. -/
theorem unit_product_eval {R : Type*} [CommRing R] (f : localRat p →+* R) (hp : 7 ≤ p)
    (a : ℕ) (precision : (p:R)^(3*(a+1)+1)=0) (c : R) :
    let m := p^(a+1)
    (∏ i ∈ range m, (1+f (unitInverse p i)*(m:R)*c)) =
      1+f (prefactorDigit hp a)*(c+c^2) := by
  intro m
  let P := localPoly p m
  let z := prefactorDigit hp a
  have digit (k : ℕ) : f ((m:localRat p)^k * P.coeff k) =
      (if k=0 then 1 else if k=1 ∨ k=2 then f z else 0) := by
    let v : localRat p := if k=0 then 1 else if k=1 ∨ k=2 then z else 0
    have eqn : f ((m:localRat p)^k * P.coeff k - v)=0 := by
      apply kill f _ _ precision
      have cv := coeff_val (p:=p) m k
      have hv : (v:ℚ) = if k=0 then 1 else if k=1 ∨ k=2 then
          -((p:ℚ)^(2*(a+1)+a)*units p 2 p)/2 else 0 := by
        dsimp only [v,z,prefactorDigit]
        split_ifs <;> rfl
      change pDvdRat p _ ((m:ℚ)^k*((P.coeff k):ℚ)-(v:ℚ))
      rw [hv]
      simpa only [P,cv] using linear_prefactor_digit hp a k
    rw [map_sub,sub_eq_zero] at eqn
    by_cases h0 : k=0
    · simpa [v,h0] using eqn
    · by_cases h12 : k=1 ∨ k=2 <;> simpa [v,h0,h12] using eqn
  let b := P.natDegree+1
  have ev := eval_eq_sum_range' (p:=P.map f) (n:=3+b)
    (lt_of_le_of_lt natDegree_map_le (by dsimp [b]; omega)) ((m:R)*c)
  have prod : (P.map f).eval ((m:R)*c) = ∏ i ∈ range m, (1+f (unitInverse p i)*(m:R)*c) := by
    simp [P,localPoly,Polynomial.map_prod,eval_prod,mul_assoc]
  rw [←prod,ev]
  have each (k : ℕ) : (P.map f).coeff k*((m:R)*c)^k =
      (if k=0 then 1 else if k=1 ∨ k=2 then f z else 0)*c^k := by
    rw [←digit,coeff_map,map_mul,map_pow,map_natCast,mul_pow]
    ring
  simp_rw [each]
  rw [sum_range_add]
  have rest : (∑ k ∈ range b, (if 3+k=0 then 1 else if 3+k=1 ∨ 3+k=2 then f z else 0)*c^(3+k))=0 := by
    apply sum_eq_zero
    intro k _
    rw [if_neg (by omega),if_neg (by omega),zero_mul]
  rw [rest,add_zero]
  norm_num [sum_range_succ,z]
  ring

#print axioms unit_product_eval
end AperyTowerHarmonic
