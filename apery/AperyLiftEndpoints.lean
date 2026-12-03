import AperyLiftWeightedSums

namespace AperyLiftEndpoints
open Finset AperyLiftWeights AperyVariation AperyContiguous AperyEndpoint AperyLiftTelescoping

variable {R : Type*} [CommRing R]

/-- Factorial-free equations for the common prefactor, the shifted prefactor
and the terminal summand. The last two shifted blocks retain the argument m. -/
theorem factorial_endpoints (n : ℕ) (a b d e : R) (I L J : ℕ → R)
    (evenN : Even (n+1)) (hJ : ∀ j<n+1, (j+1:R)*J j=1)
    (hI : den d e (n+1)*I (n+1)=1)
    (hL : den (a-d) (b-e) (n+1)*L (n+1)=1)
    (hPrev : den (a-d) (b-e) n*L n=1) :
    let N := n+1
    let m := (N:R)+1
    let A := m+a-1
    let B := m+b-1
    let G := pref N a b L
    let g := pref n a b L
    let gamma := fun x => block J x N
    G*(gamma (a-d)*gamma (b-e))=gamma a*gamma b ∧
    g*(A*B) = -G*((A-d)*(B-e)) ∧
    raw N a b I N*((2*m+a-1)*(2*m+b-1)*gamma d*gamma e)=
      (m+a)*(m+b)*gamma (m+a)*gamma (m+b) := by
  intro N m A B G g gamma
  have fac (k : ℕ) (hk : k≤N) : IsUnit (k.factorial:R) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ,Nat.cast_mul]
      exact (isUnit_iff_exists_inv.mpr ⟨J k,by simpa using hJ k (by dsimp [N] at hk; omega)⟩).mul (ih (by omega))
  have de (u v : R) : den u v N = (N.factorial:R)^2*(gamma u*gamma v) := by
    rw [den,scaled_rising J u N hJ,scaled_rising J v N hJ]
    dsimp [gamma]; ring
  have dl := hL
  change den (a-d) (b-e) N * L N=1 at dl
  rw [de] at dl
  constructor
  · dsimp only [G,pref]
    rw [evenN.neg_one_pow,one_mul,de]
    linear_combination (norm := ring) gamma a*gamma b*dl
  constructor
  · have step := inverse_step _ _ L n hPrev hL
    dsimp only [G,g,N,A,B,m,pref]
    rw [den_succ,pow_succ]
    push_cast
    linear_combination (norm := ring) -(-1:R)^n*den a b n*((n:R)+1+a)*(n+1+b)*step
  · have shift (x : R) :
        rising (m+x) N*(2*m+x-1)=(m+x)*(N.factorial:R)*gamma (m+x) := by
      rw [show 2*m+x-1=m+x+N by dsimp [m]; ring,rise_shift,scaled_rising J _ N hJ]
      ring
    have iden := hI
    change den d e N*I N=1 at iden
    rw [de] at iden
    dsimp only [raw,bin]
    rw [Nat.choose_self,Nat.cast_one,mul_one,evenN.neg_one_pow,one_mul]
    change rising (m+a) N*rising (m+b) N*I N*_=_
    calc
      _ = (rising (m+a) N*(2*m+a-1))*(rising (m+b) N*(2*m+b-1))*
          (I N*(gamma d*gamma e)) := by ring
      _ = _ := by
        rw [shift,shift]
        linear_combination (norm := ring) (m+a)*(m+b)*gamma (m+a)*gamma (m+b)*iden

theorem divided_zero (N : ℕ) (a b d e : R) (I J : ℕ → R)
    (hI : den d e 1*I 1=1) (hJ : (1:R)*J 0=1) :
    divided N a b I J 0*((1+d)*(1+e))=1 := by
  simp only [one_mul] at hJ
  simpa [divided,bin,rising,den,hJ,mul_comm,mul_assoc,mul_left_comm] using hI

#print axioms factorial_endpoints
end AperyLiftEndpoints
