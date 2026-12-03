import AperyContiguous
import AperyEndpointValues

namespace AperyContiguous
open AperyVariation AperyEndpoint PowerSeries
open scoped PowerSeries
variable {R : Type*} [CommRing R]

def rawSum (a b : R) (I : ℕ → R) (n : ℕ) :=
  ∑ k ∈ Finset.range (n+1), raw n a b I k

private theorem extend (a b : R) (I : ℕ → R) (n t : ℕ) (ht : n+1 ≤ t) :
    ∑ k ∈ Finset.range t, raw n a b I k = rawSum a b I n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc,Finset.sum_range_succ,ih (by omega)]
    simp [raw,bin,Nat.choose_eq_zero_of_lt (show n<n+1+j by omega)]

theorem raw_relation (m : ℕ) (a b d e U V W : R) (I : ℕ → R) (P : R → R)
    (hI : ∀ k < m+2, (k+1+d)*(k+1+e)*I (k+1) = I k)
    (hc : ∀ k : R, D (m+1 : R) a b k*P (k+1)-Bden d e k*P k =
      U*top (m+1 : R) a b k+V*D (m+1 : R) a b k+W*bottom (m+1 : R) k) :
    let n : R := m+1
    U*(n+a)*(n+b)*(n+1+a)*(n+1+b)*rawSum a b I (m+2) -
      V*(n+1)*(n+a)*(n+b)*rawSum a b I (m+1) + W*n*(n+1)*rawSum a b I m = 0 := by
  intro n
  have z := sum_by_parts (m+1) a b d e I P hI
  let f := base (m+1) a b I
  have hterm (j : ℕ) : f j * (D (m+1 : R) a b j*P (j+1)-Bden d e j*P j) =
      U*(n+a)*(n+b)*(n+1+a)*(n+1+b)*raw (m+2) a b I j -
      V*(n+1)*(n+a)*(n+b)*raw (m+1) a b I j + W*n*(n+1)*raw m a b I j := by
    have h₁ := base_top (m+1) j a b I
    have h₂ := base_middle (m+1) j a b I
    have h₃ := base_bottom m j a b I
    push_cast at h₁ h₂
    rw [hc]
    dsimp only [f,n]
    linear_combination (norm := ring) U*h₁+V*h₂+W*h₃
  push_cast at z
  change ∑ j ∈ Finset.range (m+1+2), f j * _ = 0 at z
  simp_rw [hterm] at z
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at z
  simpa only [extend a b I (m+2) (m+1+2) (by omega),extend a b I (m+1) (m+1+2) (by omega),
    extend a b I m (m+1+2) (by omega)] using z

theorem inverse_step (d e : R) (I : ℕ → R) (j : ℕ)
    (h : den d e j*I j=1) (h' : den d e (j+1)*I (j+1)=1) :
    (j+1+d)*(j+1+e)*I (j+1) = I j := by
  rw [den_succ] at h'
  linear_combination (norm := ring) I j*h' - ((j+1+d)*(j+1+e)*I (j+1))*h

theorem normal_relation (m : ℕ) (a b d e U V W : R) (I L : ℕ → R) (P : R → R)
    (hI : ∀ k < m+2, (k+1+d)*(k+1+e)*I (k+1) = I k)
    (hL : ∀ k < m+2, (k+1+(a-d))*(k+1+(b-e))*L (k+1) = L k)
    (hc : ∀ k : R, D (m+1 : R) a b k*P (k+1)-Bden d e k*P k =
      U*top (m+1 : R) a b k+V*D (m+1 : R) a b k+W*bottom (m+1 : R) k) :
    let n : R := m+1
    let y := fun i : ℕ => (-1:R)^i * den a b i * L i * rawSum a b I i
    U*(n+1+a-d)*(n+1+b-e)*(n+a-d)*(n+b-e)*y (m+2) +
    (n+1)*V*(n+a-d)*(n+b-e)*y (m+1) + n*(n+1)*W*y m = 0 := by
  intro n y
  let S := rawSum a b I
  have hr := raw_relation m a b d e U V W I P hI hc
  have hl₁ := hL m (by omega)
  have hl₂ := hL (m+1) (by omega)
  push_cast at hl₂
  have h₁ : (n+a-d)*(n+b-e)*L (m+1)=L m := by
    dsimp [n]; linear_combination hl₁
  have h₂ : (n+1+a-d)*(n+1+b-e)*L (m+2)=L (m+1) := by
    dsimp [n]; linear_combination hl₂
  have d₁ : den a b (m+1)=den a b m*((n+a)*(n+b)) := den_succ a b m
  have d₂ : den a b (m+2)=den a b (m+1)*((n+1+a)*(n+1+b)) := by
    simpa only [n,Nat.cast_add,Nat.cast_one] using den_succ a b (m+1)
  change U*(n+1+a-d)*(n+1+b-e)*(n+a-d)*(n+b-e)*
      ((-1:R)^(m+2)*den a b (m+2)*L (m+2)*S (m+2)) +
    (n+1)*V*(n+a-d)*(n+b-e)*((-1:R)^(m+1)*den a b (m+1)*L (m+1)*S (m+1)) +
    n*(n+1)*W*((-1:R)^m*den a b m*L m*S m) = 0
  rw [d₂,d₁,show (-1:R)^(m+2)=(-1)^m by rw [pow_add]; norm_num,pow_succ]
  let plus := U*(n+a)*(n+b)*(n+1+a)*(n+1+b)*S (m+2)
  let mid := V*(n+1)*(n+a)*(n+b)*S (m+1)
  have H : plus-mid+W*n*(n+1)*S m=0 := hr
  calc
    _ = (-1:R)^m*den a b m*(
        plus*((n+a-d)*(n+b-e)*((n+1+a-d)*(n+1+b-e)*L (m+2))) -
        mid*((n+a-d)*(n+b-e)*L (m+1)) + W*n*(n+1)*S m*L m) := by dsimp [plus,mid]; ring
    _ = 0 := by rw [h₂,h₁]; linear_combination (norm := ring) (-1:R)^m*den a b m*L m*H

#print axioms normal_relation
end AperyContiguous
