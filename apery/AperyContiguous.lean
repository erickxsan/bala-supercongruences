import AperyEndpointTerms

namespace AperyContiguous
open AperyVariation AperyEndpoint
variable {R : Type*} [CommRing R]

def bin (R : Type*) [CommRing R] (n k : ℕ) : R := (-1)^k*(n.choose k : R)

/-- Both binomial shift identities are cleared before they reach the termination index. -/
theorem bin_lower (n k : ℕ) : ((k : R)-n-1) * bin R (n+1) k = -((n+1 : R)*bin R n k) := by
  by_cases h : k ≤ n+1
  · have H := congrArg (Nat.cast : ℕ → R) (Nat.choose_mul_succ_eq n k)
    simp only [Nat.cast_mul,Nat.cast_sub h,Nat.cast_add,Nat.cast_one] at H
    dsimp only [bin]
    linear_combination (norm := ring) (-1 : R)^k*H
  · simp [bin,Nat.choose_eq_zero_of_lt (show n+1 < k by omega),Nat.choose_eq_zero_of_lt (show n < k by omega)]

theorem bin_next (n k : ℕ) : (k+1 : R)*bin R n (k+1) = ((k : R)-n)*bin R n k := by
  by_cases h : k ≤ n
  · have H := congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_right_eq n k)
    simp only [Nat.cast_mul,Nat.cast_sub h,Nat.cast_add,Nat.cast_one] at H
    simp only [bin,pow_succ]
    linear_combination (norm := ring) -(-1 : R)^k*H
  · simp [bin,Nat.choose_eq_zero_of_lt (show n < k+1 by omega),Nat.choose_eq_zero_of_lt (show n < k by omega)]

theorem rise_shift (x : R) (k : ℕ) : rising x k*(x+k) = x*rising (1+x) k :=
  (rising_succ x k).symm.trans (rising_head x k)

def raw (n : ℕ) (a b : R) (I : ℕ → R) (k : ℕ) : R :=
  bin R n k*rising ((n : R)+1+a) k*rising ((n : R)+1+b) k*I k

def base (n : ℕ) (a b : R) (I : ℕ → R) (k : ℕ) : R :=
  bin R (n+1) k*rising ((n : R)+a) k*rising ((n : R)+b) k*I k

def D (n a b k : R) := (k-n-1)*(k+n+a)*(k+n+b)
def top (n a b k : R) := (k+n+1+a)*(k+n+1+b)*(k+n+a)*(k+n+b)
def bottom (n k : R) := (k-n)*(k-n-1)
def Bden (d e k : R) := k*(k+d)*(k+e)

theorem base_step (n : ℕ) (a b d e : R) (I : ℕ → R) (k : ℕ)
    (hu : (k+1+d)*(k+1+e)*I (k+1) = I k) :
    Bden d e (k+1)*base n a b I (k+1) = D (n : R) a b k * base n a b I k := by
  have H := bin_next (R:=R) (n+1) k
  push_cast at H
  dsimp only [base,Bden,D]
  rw [rising_succ,rising_succ]
  linear_combination (norm := ring)
    rising ((n : R)+a) k*rising ((n : R)+b) k*((n : R)+a+k)*((n : R)+b+k)*
      ((k+1+d)*(k+1+e)*I (k+1))*H +
    ((k : R)-(n+1))*bin R (n+1) k*rising ((n : R)+a) k*rising ((n : R)+b) k*
      ((n : R)+a+k)*((n : R)+b+k)*hu

theorem base_middle (n k : ℕ) (a b : R) (I : ℕ → R) :
    D (n : R) a b k * base n a b I k =
      -((n+1 : R)*(n+a)*(n+b))*raw n a b I k := by
  let x := (n : R)+a
  let y := (n : R)+b
  have sx : rising x k*(x+k)=x*rising ((n : R)+1+a) k := by
    rw [rise_shift,show (1+x)=(n : R)+1+a by dsimp [x]; ring]
  have sy : rising y k*(y+k)=y*rising ((n : R)+1+b) k := by
    rw [rise_shift,show (1+y)=(n : R)+1+b by dsimp [y]; ring]
  calc
    _ = (((k : R)-n-1)*bin R (n+1) k) * (rising x k*(x+k)) * (rising y k*(y+k)) * I k := by dsimp [D,base,x,y]; ring
    _ = _ := by rw [bin_lower,sx,sy]; dsimp [raw,x,y]; ring

theorem base_bottom (m k : ℕ) (a b : R) (I : ℕ → R) :
    bottom (m+1 : R) k * base (m+1) a b I k = (m+1 : R)*(m+2)*raw m a b I k := by
  have s := bin_lower (R:=R) (m+1) k
  have t := bin_lower (R:=R) m k
  push_cast at s
  dsimp only [bottom,base,raw]
  push_cast
  linear_combination (norm := ring) (rising ((m : R)+1+a) k*rising ((m : R)+1+b) k*I k)*
    (((k : R)-m-1)*s - ((m : R)+2)*t)

theorem base_top (n k : ℕ) (a b : R) (I : ℕ → R) :
    top (n : R) a b k * base n a b I k =
      ((n : R)+a)*(n+b)*(n+1+a)*(n+1+b)*raw (n+1) a b I k := by
  have shift (x : R) : ((k : R)+n+1+x)*((k : R)+n+x)*rising ((n : R)+x) k =
      ((n : R)+x)*(n+1+x)*rising ((n : R)+1+1+x) k := by
    have h₁ := rise_shift ((n : R)+x) k
    have h₂ := rise_shift ((n : R)+1+x) k
    rw [show 1+((n : R)+x)=n+1+x by ring] at h₁
    rw [show 1+((n : R)+1+x)=n+1+1+x by ring] at h₂
    linear_combination (norm := ring) ((n : R)+1+x+k)*h₁+((n : R)+x)*h₂
  calc
    _ = bin R (n+1) k * (((k : R)+n+1+a)*((k : R)+n+a)*rising ((n : R)+a) k) *
        (((k : R)+n+1+b)*((k : R)+n+b)*rising ((n : R)+b) k) * I k := by dsimp [top,base]; ring
    _ = _ := by rw [shift,shift]; dsimp only [raw]; push_cast; ring

theorem sum_by_parts (n : ℕ) (a b d e : R) (I : ℕ → R) (P : R → R)
    (hI : ∀ k < n+1, (k+1+d)*(k+1+e)*I (k+1) = I k) :
    ∑ k ∈ Finset.range (n+2), base n a b I k * (D (n : R) a b k*P (k+1)-Bden d e k*P k) = 0 := by
  let F (k : ℕ) := Bden d e k*base n a b I k*P k
  have term (k : ℕ) (hk : k < n+2) :
      base n a b I k * (D (n : R) a b k*P (k+1)-Bden d e k*P k) = F (k+1)-F k := by
    dsimp only [F]
    push_cast
    by_cases h : k < n+1
    · linear_combination (norm := ring) -P (k+1)*base_step n a b d e I k (hI k h)
    · obtain rfl : k=n+1 := by omega
      simp only [D,Bden,base,bin,Nat.choose_eq_zero_of_lt (show n+1<n+1+1 by omega),Nat.cast_zero,
        mul_zero,zero_mul,Nat.cast_add,Nat.cast_one]
      ring
  rw [Finset.sum_congr rfl (fun k hk => term k (Finset.mem_range.mp hk)),Finset.sum_range_sub]
  simp [F,Bden,base,bin,Nat.choose_eq_zero_of_lt (show n+1<n+2 by omega)]

#print axioms sum_by_parts
end AperyContiguous
