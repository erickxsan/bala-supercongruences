import AperyLiftWeights

namespace AperyLiftWeights
open Finset AperyVariation AperyContiguous AperyEndpoint AperyLiftTelescoping
variable {R : Type*} [CommRing R]

def moment (J : ℕ → R) (n k : ℕ) := ∑ i ∈ range n, (J i)^k
def doubleMoment (J : ℕ → R) (n : ℕ) := ∑ i ∈ range n, (J i)^2*H J i

/-- Weighted replacement of the entire main sum; the terminal term is included. -/
theorem main_sum (N : ℕ) (a b d e W : R) (I J : ℕ → R) (M : Ideal R)
    (hm : (N:R)+1∈M) (ha : a∈M) (hb : b∈M) (hd : d∈M) (he : e∈M)
    (i0 : I 0=1) (hJ : ∀ j<N, (j+1:R)*J j=1) (hI : ∀ j≤N, den d e j*I j=1)
    (ann : ∀ x∈M, ∀ y∈M, W*((N:R)+1+a)*(N+1+b)*x*y=0) :
    let m := (N:R)+1
    W*rawSum a b I N = W*(1+(m+a)*(m+b)*
      (moment J N 2+(m+a+b-d-e)*doubleMoment J N-(m+d+e)*moment J N 3)) := by
  intro m
  let factor := W*(m+a)*(m+b)
  have each (i : ℕ) (hi : i ∈ range N) :
      W*raw N a b I (i+1) = factor*((J i)^2+(m+a+b-d-e)*((J i)^2*H J i)-(m+d+e)*(J i)^3) := by
    have hi' := mem_range.mp hi
    have h := weighted_term N i a b d e W I J M hm ha hb hd he
      (fun j hj => hJ j (by omega)) (hI _ (by omega)) ann
    change _ = factor*(J i)^2*(1+(2*m+a+b)*H J i-(m+d+e)*H J (i+1)) at h
    rw [show H J (i+1)=H J i+J i from sum_range_succ ..] at h
    linear_combination (norm := ring) h
  have zero : raw N a b I 0=1 := by simp [raw,bin,rising,i0]
  rw [rawSum,sum_range_succ',zero,mul_add,mul_one,mul_sum,sum_congr rfl each]
  simp only [←mul_sum,sum_sub_distrib,sum_add_distrib,moment,doubleMoment]
  dsimp only [factor]; ring

private theorem raw_weight_zero (N i : ℕ) (a b d e W : R) (I J : ℕ → R) (M : Ideal R)
    (hm : (N:R)+1∈M) (ha : a∈M) (hb : b∈M) (hd : d∈M) (he : e∈M)
    (hJ : ∀ j < i+1, (j+1:R)*J j=1) (hI : den d e (i+1)*I (i+1)=1)
    (ann : ∀ x∈M, W*((N:R)+1+a)*(N+1+b)*x=0) :
    W*raw N a b I (i+1)=W*((N:R)+1+a)*(N+1+b)*(J i)^2 := by
  let m := (N:R)+1
  let q := W*(m+a)*(m+b)
  have h := weighted_term N i a b d e W I J M hm ha hb hd he hJ hI
    (fun x hx y _ => by rw [ann x hx,zero_mul])
  have qm : q*m=0 := ann m hm
  have qa : q*a=0 := ann a ha
  have qb : q*b=0 := ann b hb
  have qd : q*d=0 := ann d hd
  have qe : q*e=0 := ann e he
  change _=q*(J i)^2*(1+(2*m+a+b)*H J i-(m+d+e)*H J (i+1)) at h
  change _=q*(J i)^2
  linear_combination (norm := ring) h + (J i)^2*
    (H J i*(2*qm+qa+qb)-H J (i+1)*(qm+qd+qe))

/-- After multiplying by the constant remainder only the zeroth order of
each positive-index divided term is needed. -/
theorem auxiliary_sum (n : ℕ) (a b d e W : R) (I J : ℕ → R) (M : Ideal R)
    (hm : ((n+1:ℕ):R)+1∈M) (ha : a∈M) (hb : b∈M) (hd : d∈M) (he : e∈M)
    (hJ : ∀ j<n+1, (j+1:R)*J j=1) (hI : ∀ j≤n+1, den d e j*I j=1)
    (ann : ∀ x∈M, W*(((n+1:ℕ):R)+1+a)*(((n+1:ℕ):R)+1+b)*x=0) :
    let m := ((n+1:ℕ):R)+1
    W*(∑ i ∈ range (n+1), divided (n+1) a b I J i) =
    W*divided (n+1) a b I J 0 +
    W*(m+a)*(m+b)*(∑ i ∈ range n, (J i)^2*(J (i+1))^3) := by
  intro m
  let q := W*(m+a)*(m+b)
  rw [sum_range_succ',mul_add,mul_sum,mul_sum,add_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  let k := i+1
  let t := divided (n+1) a b I J k
  let x : R := k+1
  have hx : x*J k=1 := hJ k (by dsimp [k]; omega)
  have inv := inverse_step d e I k (hI k (by dsimp [k]; omega)) (hI (k+1) (by dsimp [k]; omega))
  have step := (divided_steps (n+1) k a b d e I J inv hx).1
  change x*(x+d)*(x+e)*t=raw (n+1) a b I k at step
  have rawEq := raw_weight_zero (n+1) i a b d e W I J M hm ha hb hd he
    (fun j hj => hJ j (by omega)) (hI (i+1) (by omega)) ann
  change W*raw (n+1) a b I k=q*(J i)^2 at rawEq
  have un : IsUnit (x*(x+d)*(x+e)) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨J k*den d e k*I (k+1),?_⟩
    have denEq := hI (k+1) (by dsimp [k]; omega)
    rw [den_succ] at denEq
    change den d e k*((x+d)*(x+e))*I (k+1)=1 at denEq
    linear_combination (norm := ring) x*J k*denEq+hx
  have qd : q*d=0 := ann d hd
  have qe : q*e=0 := ann e he
  change W*t=q*((J i)^2*(J k)^3)
  apply un.mul_right_cancel
  linear_combination (norm := ring) W*step+rawEq - (J i)^2*
    (q*((x*J k)^2+x*J k+1)*hx+(J k)^3*(x^2*(qd+qe)+x*e*qd))

#print axioms main_sum
#print axioms auxiliary_sum
end AperyLiftWeights
