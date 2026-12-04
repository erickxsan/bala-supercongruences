import Representation
import A372214Case

namespace TheoremB
open A372214.Framing A372214.Cyclotomic PowerSeries
noncomputable section

@[simp] theorem R_neg_one : R (-1) = 1 := by
  have h : num (-1) = den := by apply Units.ext; change 1+C (-1:ℤ)*X=(1-X:S); simp [sub_eq_add_neg]
  simp [R,h]

@[simp] theorem G_neg_one : G (-1) = 1 := by
  simp [G,framed,R_neg_one]

theorem K_neg_one : K (-1) = mk 1 := by
  have hφ : (phi (-1):S) = 1-X := by simp [phi]
  have hd := has_ld (phi (-1))
  unfold HasLD at hd
  rw [hφ,theta_sub,theta_one,theta_X] at hd
  apply (phi (-1)).isUnit.mul_right_cancel
  rw [hφ,K,sub_mul,one_mul,←hd,mk_one_mul_one_sub_eq_one]; ring

theorem main_neg_one (n P Q : ℕ) (t : ℤ) :
    coeff (n*P) (K (-1)*((R (-1)^(t*P):Sˣ):S)) =
    coeff (n*Q) (K (-1)*((R (-1)^(t*Q):Sˣ):S)) := by simp [K_neg_one]

theorem taylor_neg_one (m : ℤ) (N : ℕ) : a (-1) m N = 1 := by
  rw [repr_taylor]; simp [K_neg_one]

theorem taylor_two_one (p : ℕ) (hp : p.Prime) (hp5 : 5≤p) (n r : ℕ)
    (hn : 1≤n) (hr : 1≤r) :
    (p:ℤ)^(3*r) ∣ a 2 1 (n*p^r)-a 2 1 (n*p^(r-1)) := by
  have h (N : ℕ) : a 2 1 N = sumA (G 2) N := by simp [a,sumA]
  rw [h,h]
  apply a372214 _ _ p hp hp5 n r hn hr
  simpa using G_equation 2

end
end TheoremB
