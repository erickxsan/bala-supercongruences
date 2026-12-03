import AperyCubicScale

namespace AperySigned
open OMA.S_oeis_a363984 OMA.S_oeis_a363984.Whipple Finset

private theorem down (x : ℤ) (k : ℕ) :
    x*Ring.choose (x-1) k=(x-k)*Ring.choose x k := by
  cases k with
  | zero => simp
  | succ k =>
    have pas := Ring.choose_succ_succ (x-1) k
    rw [sub_add_cancel] at pas
    have mass := choose_mass_identity x (Nat.succ_pos k)
    rw [Nat.add_one_sub_one] at mass
    push_cast at *
    linear_combination mass-x*pas

theorem reflected (x : ℤ) (k : ℕ) : P (-x) k=E (x-1) k := by
  rw [P,show -x+k= -(x-k) by ring,Ring.choose_neg]
  change ((Int.negOnePow k : ℤˣ):ℤ)*Ring.choose _ k=_
  rw [Int.coe_negOnePow_natCast,show x-k+k-1=x-1 by ring,E]

private theorem E_down (x : ℤ) (k : ℕ) : x*E (x-1) k=(x-k)*E x k := by
  dsimp [E]; linear_combination (-1:ℤ)^k*down x k

private theorem P_down (x : ℤ) (k : ℕ) : (x+k)*P (x-1) k=x*P x k := by
  simpa only [P,show x-1+(k:ℤ)=x+k-1 by ring,add_sub_cancel_right] using down (x+k) k

def middleTerm (x : ℤ) (k : ℕ) : ℤ := E x k^2*P (x-1) k
def boundaryTerm (x : ℤ) (k : ℕ) : ℤ := 2*(k:ℤ)^3*(k-x)*middleTerm x k

private theorem middle_step (x : ℤ) (k : ℕ) :
    (k+1:ℤ)^3*middleTerm x (k+1)=(x-k)^2*(x+k)*middleTerm x k := by
  have e := E_mass_identity x (Nat.succ_pos k)
  simp only [Nat.cast_add_one,Nat.add_one_sub_one,reflected] at e
  have f : (k+1:ℤ)*E x (k+1)=-(x-k)*E x k := by linear_combination e-E_down x k
  have p := P_step (x-1) (Nat.succ_pos k)
  simp only [Nat.cast_add_one,Nat.add_one_sub_one] at p
  have g : (k+1:ℤ)*P (x-1) (k+1)=(x+k)*P (x-1) k := by linear_combination p
  calc
    _ = ((k+1:ℤ)*E x (k+1))^2*((k+1:ℤ)*P (x-1) (k+1)) := by dsimp [middleTerm]; ring
    _ = _ := by rw [f,g]; dsimp [middleTerm]; ring

/-- A signed summand identity for the unshifted binomial Apéry sum. -/
theorem telescope (x : ℤ) (k : ℕ) :
    x*(-x*k*(3*x-k)*term x k+(2-3*x)*x^2*(P (-x) k^2*P x k)-
      x^3*term (x-1) k+2*x^3*term x k)=boundaryTerm x (k+1)-boundaryTerm x k := by
  let F := term x k
  let G := middleTerm x k
  have shift : x*F=(x+k)*G := by
    dsimp [F,G,term,middleTerm]
    linear_combination -(E x k)^2*P_down x k
  have W : x^2*(P (-x) k^2*P x k)=(x-k)^2*F := by
    rw [reflected]; dsimp [F,term]
    calc
      _ = (x*E (x-1) k)^2*P x k := by ring
      _ = _ := by rw [E_down]; ring
  have prev : x^2*term (x-1) k=(x-k)^2*G := by
    dsimp [term,G,middleTerm]
    calc
      _ = (x*E (x-1) k)^2*P (x-1) k := by ring
      _ = _ := by rw [E_down]; ring
  dsimp only [boundaryTerm]
  push_cast
  change x*(-x*k*(3*x-k)*F+(2-3*x)*x^2*(P (-x) k^2*P x k)-x^3*term (x-1) k+2*x^3*F)=_
  linear_combination (norm := ring)
    x*(2-3*x)*W-x^2*prev+(-x*k*(3*x-k)+(2-3*x)*(x-k)^2+2*x^3)*shift
    -2*(k+1-x)*middle_step x k

#print axioms telescope
end AperySigned

