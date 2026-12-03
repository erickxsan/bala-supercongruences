import AperyReflection
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic
namespace AperyBilateral
open Finset Polynomial

private theorem bin_transform {R : Type*} [CommRing R] (z y : R) (n : ℕ) :
    (∑ j ∈ range (n+1), (-1:R)^j * n.choose j * z^(n+j)*(1+y)^(n+j)) =
    (-1)^n * ∑ j ∈ range (n+1), (n.choose j : R) * z^(n+j)*(z-1)^(n-j)*(1+y)^n*y^j := by
  have h₁ := add_pow (-(z*(1+y))) (1:R) n
  have h₂ := add_pow (z*y) (z-1) n
  have L : (∑ j ∈ range (n+1), (-1:R)^j * n.choose j * z^(n+j)*(1+y)^(n+j)) =
      z^n*(1+y)^n*((-(z*(1+y)))+1)^n := by
    rw [h₁,mul_sum]; apply sum_congr rfl
    intro j _
    rw [show -(z*(1+y))=(-1)*(z*(1+y)) by ring]
    simp only [pow_add,mul_pow,one_pow]; ring
  have R' : (∑ j ∈ range (n+1), (n.choose j : R)*z^(n+j)*(z-1)^(n-j)*(1+y)^n*y^j) =
      z^n*(1+y)^n*(z*y+(z-1))^n := by
    rw [h₂,mul_sum]; apply sum_congr rfl; intro j _
    simp only [pow_add,mul_pow]; ring
  rw [L,R',show -(z*(1+y))+1=(-1)*(z*y+(z-1)) by ring,mul_pow]; ring

private theorem once {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (∑ j ∈ range (n+1), ((-1:R)^j*n.choose j*z^(n+j))*((n+j).choose j : R)) =
    (-1)^n*∑ j ∈ range (n+1), (n.choose j : R)*z^(n+j)*(z-1)^(n-j)*n.choose j := by
  have h := congrArg (fun f : R[X] => f.coeff n) (bin_transform (C z) X n)
  rw [finset_sum_coeff,show (-1:R[X])^n = C ((-1:R)^n) by simp,coeff_C_mul,finset_sum_coeff] at h
  convert h using 1
  · apply sum_congr rfl; intro j _
    rw [show (-1:R[X])^j*n.choose j*(C z)^(n+j)=C ((-1:R)^j*n.choose j*z^(n+j)) by simp,
      coeff_C_mul,coeff_one_add_X_pow,Nat.choose_symm_add]
  · congr 1
    apply sum_congr rfl; intro j hj
    have hj' : j≤n := by have := mem_range.mp hj; omega
    rw [coeff_mul_X_pow',if_pos hj',show (n.choose j : R[X])*(C z)^(n+j)*(C z-1)^(n-j)=
      C ((n.choose j : R)*z^(n+j)*(z-1)^(n-j)) by simp,coeff_C_mul,coeff_one_add_X_pow,Nat.choose_symm hj']

theorem alternating (n : ℕ) :
    (∑ j ∈ range (n+1), (-1:ℤ)^j*n.choose j*((n+j).choose j:ℤ)^2) =
    (-1)^n*(AperyReflection.BN n : ℤ) := by
  have h := congrArg (fun f : ℤ[X] => f.coeff n) (once (1+X : ℤ[X]) n)
  rw [finset_sum_coeff,show (-1:ℤ[X])^n=C ((-1:ℤ)^n) by simp,coeff_C_mul,finset_sum_coeff] at h
  change _=(-1:ℤ)^n*↑(∑ j ∈ range (n+1), n.choose j^2*(n+j).choose j)
  push_cast
  convert h using 1
  · apply sum_congr rfl; intro j _
    rw [show (-1:ℤ[X])^j*(n.choose j : ℤ[X])*(1+X)^(n+j)*((n+j).choose j : ℤ[X])=
      C ((-1:ℤ)^j*n.choose j*(↑((n+j).choose j):ℤ))*(1+X)^(n+j) by simp; ring,
      coeff_C_mul,coeff_one_add_X_pow,Nat.choose_symm_add]; ring
  · congr 1; apply sum_congr rfl; intro j hj
    have hj' : j≤n := by have := mem_range.mp hj; omega
    rw [show (n.choose j : ℤ[X])*(1+X)^(n+j)*(1+X-1)^(n-j)*(n.choose j : ℤ[X]) =
      C ((n.choose j : ℤ)^2)*((1+X)^(n+j)*X^(n-j)) by simp; ring,
      coeff_C_mul,coeff_mul_X_pow',if_pos (Nat.sub_le ..),Nat.sub_sub_self hj',coeff_one_add_X_pow]
#print axioms alternating
end AperyBilateral
