import AperyLiftTelescoping
import AperyContiguousSum

namespace AperyLiftTelescoping
open Finset AperyVariation AperyEndpoint AperyContiguous
variable {R : Type*} [CommRing R]

/-- Common factor of two consecutive hypergeometric terms, with
the inverse of the ordinary integer i+1 supplied by J. -/
def divided (n : ℕ) (a b : R) (I J : ℕ → R) (i : ℕ) :=
  bin R n i * rising ((n:R)+1+a) i * rising ((n:R)+1+b) i * I (i+1)*J i

def pref (n : ℕ) (a b : R) (L : ℕ → R) := (-1:R)^n*den a b n*L n

theorem divided_steps (n i : ℕ) (a b d e : R) (I J : ℕ → R)
    (hi : (i+1+d)*(i+1+e)*I (i+1)=I i) (hj : (i+1:R)*J i=1) :
    (i+1:R)*(i+1+d)*(i+1+e)*divided n a b I J i = raw n a b I i ∧
    ((i:R)-n)*(i+1+(n+a))*(i+1+(n+b))*divided n a b I J i = raw n a b I (i+1) := by
  let U := bin R n i*rising ((n:R)+1+a) i*rising ((n:R)+1+b) i
  constructor
  · change _*(U*I (i+1)*J i)=U*I i
    linear_combination (norm := ring) U*hi + U*((i+1+d)*(i+1+e)*I (i+1))*hj
  · have bn := bin_next (R:=R) n i
    dsimp only [divided,raw]
    rw [rising_succ,rising_succ]
    linear_combination (norm := ring)
      (rising ((n:R)+1+a) i*rising ((n:R)+1+b) i*(i+1+(n+a))*(i+1+(n+b))*I (i+1))*
      (-J i*bn + bin R n (i+1)*hj)

theorem previous_term (n i : ℕ) (a b : R) (I J : ℕ → R) (hj : (i+1:R)*J i=1) :
    (-((n:R)+1))*raw n a b I (i+1) =
      ((n:R)+1+a)*(n+1+b)*((i:R)-n-1)*(i-n)*divided (n+1) a b I J i := by
  have l := bin_lower (R:=R) n (i+1)
  have t := bin_next (R:=R) (n+1) i
  push_cast at l t
  have h : (-((n:R)+1))*bin R n (i+1) =
      ((i:R)-n-1)*(i-n)*bin R (n+1) i*J i := by
    linear_combination (norm := ring) -l +
      (i-n)*J i*t - (i-n)*bin R (n+1) (i+1)*hj
  dsimp only [raw,divided]
  rw [rising_head,rising_head]
  push_cast
  rw [show 1+((n:R)+1+a)=n+1+1+a by ring,show 1+((n:R)+1+b)=n+1+1+b by ring]
  linear_combination (norm := ring) ((n:R)+1+a)*(n+1+b)*
    rising ((n:R)+1+1+a) i*rising ((n:R)+1+1+b) i*I (i+1)*h

/-- Exact two-endpoint identity for the original normalized terminating sums.
It applies over a residue ring as soon as the indicated denominators are units. -/
theorem raw_boundary (n : ℕ) (a b d e bstar : R) (I L J : ℕ → R)
    (hI : ∀ i<n+1, (i+1+d)*(i+1+e)*I (i+1)=I i)
    (hL : (n+1+(a-d))*(n+1+(b-e))*L (n+1)=L n)
    (hJ : ∀ i<n+1, (i+1:R)*J i=1) (i0 : I 0=1) :
    let m := (n:R)+2
    let A := (n:R)+1+a
    let B := (n:R)+1+b
    let c := certificate m A B d e
    let K := (A-d)*(B-e)
    let G := pref (n+1) a b L
    let g := pref n a b L
    let f := raw (n+1) a b I
    let t := divided (n+1) a b I J
    (1-m)*c.det*(g*rawSum a b I n-bstar*(G*rawSum a b I (n+1))) =
      (1-m)*(G*((-bstar*c.det-K*c.u)*rawSum a b I (n+1) +
      K*c.l+K*(c.u-c.l-(m-1)*c.w)*f (n+1) - K*c.rem*(∑ i ∈ range (n+1), t i)) +
      g*c.det) := by
  intro m A B c K G g f t
  have idx : ((n+1:ℕ):R)=m-1 := by dsimp [m]; push_cast; ring
  have zero : f 0=1 := by simp [f,raw,bin,rising,i0]
  have st (i : ℕ) (h : i<n+1) := divided_steps (n+1) i a b d e I J (hI i h) (hJ i h)
  have tel := telescope m A B d e f t (n+1) (fun i h => (st i h).1) (fun i h => by
    have q := (st i h).2
    dsimp only [f,t,m,A,B]; push_cast at q; linear_combination q)
  dsimp only at tel
  change c.det*_=(1-m)*(c.u*_+c.l*(f (n+1)-f 0)+c.w*((n+1:ℕ):R)*f (n+1)+c.rem*_) at tel
  rw [idx,zero] at tel
  have rel : g*A*B = -G*K := by
    dsimp only [g,G,K,A,B,pref]
    rw [den_succ,pow_succ]
    linear_combination (norm := ring) -(-1:R)^n*den a b n*((n:R)+1+a)*(n+1+b)*hL
  have ext : rawSum a b I n = 1 + ∑ i ∈ range (n+1), raw n a b I (i+1) := by
    have zero' : raw n a b I (n+1)=0 := by simp [raw,bin]
    have h := sum_range_succ' (raw n a b I) (n+1)
    rw [sum_range_succ,zero',add_zero] at h
    simpa [rawSum,raw,bin,rising,i0,add_comm] using h
  have prev : (1-m)*(g*rawSum a b I n) = (1-m)*g -
      G*K*(∑ i ∈ range (n+1), ((i+1:R)-m)*(i+2-m)*t i) := by
    rw [ext,mul_add,mul_one,mul_add,sub_eq_add_neg ((1-m)*g),← neg_mul,← neg_mul,
      ← mul_assoc (1-m),mul_sum,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    have step := previous_term n i a b I J (hJ i (mem_range.mp hi))
    change _ = -G*K*(_*_*t i)
    change -_*_ = A*B*_*_*t i at step
    dsimp only [m]
    linear_combination (norm := ring) g*step + (((i:R)-n-1)*(i-n)*t i)*rel
  have whole : rawSum a b I (n+1) = (∑ i ∈ range (n+1), f i)+f (n+1) := sum_range_succ ..
  rw [whole]
  linear_combination (norm := ring) c.det*prev-G*K*tel

#print axioms raw_boundary
end AperyLiftTelescoping
