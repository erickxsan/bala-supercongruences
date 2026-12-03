import AperyEndpointTerms

namespace AperyLiftTelescoping
open Finset
variable {R : Type*} [CommRing R]

/-- Coefficients of the lifted partial fraction certificate after clearing
the determinant. The fourth entry is the constant remainder. -/
structure Certificate (R : Type*) where
  det : R
  u : R
  l : R
  w : R
  rem : R

def certificate (m A B d e : R) : Certificate R :=
  let S := A+B-m-d-e
  let T := A*B-m*(A+B)-d*e
  let C := -m*A*B
  let P := T-S*(d+e)
  let Q := C-S*d*e
  let det := (1-m)*(S*Q-T*P)
  let l := Q-(1-2*m)*P
  let w := S*(1-2*m)-T
  ⟨det,-(1+S)*w,l,w,m*(l*A*B-det)⟩

theorem certificate_origin :
    (certificate (0:R) (-1) (-1) 0 0).det = -1 := by
  simp [certificate]

theorem certificate_identity (m A B d e x : R) :
    let c := certificate m A B d e
    let D := (x+d)*(x+e)
    let N := (x+A)*(x+B)
    c.det*(x-m)*(x+1-m) = (1-m)*(c.u*x*D +
      c.l*((x-m)*N-x*D) + c.w*(x*(x-m)*N-(x-1)*x*D) + c.rem) := by
  dsimp [certificate]
  ring

/-- Exact lifted summation, including the contribution of the remainder.
Here tᵢ is fᵢ divided by (i+1)(i+1+d)(i+1+e). -/
theorem telescope (m A B d e : R) (f t : ℕ → R) (n : ℕ)
    (den : ∀ i<n, (i+1:R)*(i+1+d)*(i+1+e)*t i = f i)
    (num : ∀ i<n, ((i+1:R)-m)*(i+1+A)*(i+1+B)*t i = f (i+1)) :
    let c := certificate m A B d e
    c.det * (∑ i ∈ range n, ((i+1:R)-m)*(i+2-m)*t i) =
    (1-m)*(c.u*(∑ i ∈ range n, f i) + c.l*(f n-f 0) +
      c.w*n*f n + c.rem*(∑ i ∈ range n, t i)) := by
  dsimp only
  let c := certificate m A B d e
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => den i (by omega)) (fun i hi => num i (by omega))
    have h := certificate_identity m A B d e ((n:R)+1)
    dsimp only at h
    rw [sum_range_succ,sum_range_succ,sum_range_succ]
    push_cast
    linear_combination (norm := ring) prev + t n * h +
      (1-m)*(c.u-c.l-c.w*n)*den n (by omega) +
      (1-m)*(c.l+c.w*(n+1))*num n (by omega)

/-- Endpoint evaluation with G the common prefactor, P=K/(AB),
b the coefficient of the last solution, and m=n+1. -/
theorem boundary (m A B d e G P K b Y₁ Y₂ : R) (f t : ℕ → R) (n : ℕ)
    (idx : (n:R)=m-1) (f0 : f 0=1)
    (den : ∀ i<n, (i+1:R)*(i+1+d)*(i+1+e)*t i = f i)
    (num : ∀ i<n, ((i+1:R)-m)*(i+1+A)*(i+1+B)*t i = f (i+1))
    (last : Y₁=G*(∑ i ∈ range (n+1), f i))
    (previous : (1-m)*Y₂ = -(1-m)*G*P -
      G*K*(∑ i ∈ range n, ((i+1:R)-m)*(i+2-m)*t i)) :
    let c := certificate m A B d e
    (1-m)*c.det*(Y₂-b*Y₁) =
    (1-m)*G*((-b*c.det-K*c.u)*(∑ i ∈ range (n+1), f i) -
      P*c.det+K*c.l+K*(c.u-c.l-(m-1)*c.w)*f n -
      K*c.rem*(∑ i ∈ range n, t i)) := by
  dsimp only
  have h := telescope m A B d e f t n den num
  dsimp only at h
  rw [idx,f0] at h
  rw [last,sum_range_succ]
  linear_combination (norm := ring) (certificate m A B d e).det*previous - G*K*h

#print axioms certificate_identity
#print axioms boundary
end AperyLiftTelescoping
