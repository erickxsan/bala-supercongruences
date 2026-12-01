import Mathlib

namespace OMA.S_oeis_a363984.Whipple
open Finset Polynomial
noncomputable section

variable {R : Type*} [CommRing R] [BinomialRing R]

def P (x : R) (k : ℕ) := Ring.choose (x + k) k
def E (x : R) (k : ℕ) := (-1)^k * Ring.choose x k

def lhs (x : R) (j : ℕ) : R :=
  j * ((-1)^j * ∑ k ∈ Icc j (2*j), Ring.choose x k * P x k *
    ((k.choose j * (k+j-1).choose j * (2*j).choose k : ℕ) : R))

def rhs (x : R) (j : ℕ) : R :=
  x * P x j * ∑ i ∈ range j, E x i * E x (i+j) * P x (j-i) * P x (j-i-1)

theorem map_lhs {S : Type*} [CommRing S] [BinomialRing S]
    (f : R →+* S) (x : R) (j : ℕ) : f (lhs x j) = lhs (f x) j := by
  simp [lhs, P, map_sum, Ring.map_choose]

theorem map_rhs {S : Type*} [CommRing S] [BinomialRing S]
    (f : R →+* S) (x : R) (j : ℕ) : f (rhs x j) = rhs (f x) j := by
  simp [rhs, P, E, map_sum, Ring.map_choose]

theorem of_polynomial (j : ℕ) (h : lhs (X : ℚ[X]) j = rhs X j) (x : ℤ) :
    lhs x j = rhs x j := by
  apply (Int.cast_injective (α := ℚ))
  change (Int.castRingHom ℚ) _ = (Int.castRingHom ℚ) _
  rw [map_lhs, map_rhs]
  change lhs (x : ℚ) j = rhs (x : ℚ) j
  simpa only [map_lhs, map_rhs, coe_evalRingHom, eval_X] using
    congrArg (evalRingHom (x : ℚ)) h

private theorem choose_step (u : ℚ[X]) (k : ℕ) :
    (↑(k+1) : ℚ[X]) * Ring.choose u (k+1) = Ring.choose u k * (u-k) := by
  apply (mul_left_cancel₀ (show (k.factorial : ℚ[X]) ≠ 0 by exact_mod_cast k.factorial_ne_zero))
  rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_comm, ← Nat.factorial_succ, ← mul_assoc]
  simp only [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    descPochhammer_succ_right, smeval_mul, smeval_sub, smeval_X, smeval_natCast, pow_one, pow_zero, nsmul_one]

private theorem deg_choose (u : ℚ[X]) (hu : u.natDegree ≤ 1) (k : ℕ) :
    (Ring.choose u k).natDegree ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases h : Ring.choose u (k+1) = 0
    · simp [h]
    have hk := congrArg natDegree (choose_step u k)
    rw [natDegree_mul (by exact_mod_cast Nat.succ_ne_zero k) h] at hk
    simp only [natDegree_natCast, zero_add] at hk
    rw [hk]
    refine natDegree_mul_le.trans (Nat.add_le_add ih ?_)
    exact (natDegree_sub_le ..).trans (by simpa using hu)

private theorem deg_P (k : ℕ) : (P (X : ℚ[X]) k).natDegree ≤ k :=
  deg_choose _ ((natDegree_add_le ..).trans (by simp)) _

private theorem deg_E (k : ℕ) : (E (X : ℚ[X]) k).natDegree ≤ k := by
  unfold E
  refine natDegree_mul_le.trans ?_
  have hc : ((-1 : ℚ[X]) ^ k).natDegree = 0 := by simp
  simpa [hc] using deg_choose (X : ℚ[X]) (by simp) k

theorem deg_lhs (j : ℕ) : (lhs (X : ℚ[X]) j).natDegree ≤ 4*j := by
  unfold lhs
  refine natDegree_mul_le.trans ?_
  simp only [natDegree_natCast, zero_add]
  refine natDegree_mul_le.trans ?_
  simp only [natDegree_pow, natDegree_neg, natDegree_one, mul_zero, zero_add]
  apply natDegree_sum_le_of_forall_le
  intro k hk
  refine natDegree_mul_le.trans ?_
  simp only [natDegree_natCast, add_zero]
  refine natDegree_mul_le.trans ((Nat.add_le_add (deg_choose X (by simp) k) (deg_P k)).trans ?_)
  have := (mem_Icc.mp hk).2
  omega

theorem deg_rhs (j : ℕ) (hj : 0 < j) : (rhs (X : ℚ[X]) j).natDegree ≤ 4*j := by
  unfold rhs
  refine natDegree_mul_le.trans ((Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (le_of_eq (natDegree_X (R := ℚ))) (deg_P j)))
    (natDegree_sum_le_of_forall_le _ _ (n := 3*j-1) ?_)).trans (by omega))
  intro i hi
  have := mem_range.mp hi
  refine (natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add (deg_E i) (deg_E (i+j)))) (deg_P (j-i))))
      (deg_P (j-i-1)))).trans (by omega)

-- Signed binomial summation on the antidiagonal k+l=n.
private def B : ℕ → (ℕ → ℕ → ℚ) → ℚ
  | 0, F => F 0 0
  | n+1, F => B n (fun k l => F k (l+1) - F (k+1) l)

private theorem B_congr {n} {F G : ℕ → ℕ → ℚ}
    (h : ∀ k l, k+l=n → F k l = G k l) : B n F = B n G := by
  induction n generalizing F G with
  | zero => exact h 0 0 rfl
  | succ n ih =>
    apply ih
    intro k l hkl
    rw [h k (l+1) (by omega), h (k+1) l (by omega)]

private theorem B_linear (n : ℕ) (F G : ℕ → ℕ → ℚ) (a b : ℚ) :
    B n (fun k l => a*F k l + b*G k l) = a*B n F + b*B n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    simp only [B]
    rw [← ih]
    apply B_congr
    intros
    ring

private theorem B_parts (n : ℕ) (F : ℕ → ℕ → ℚ) :
    B n (fun k l => k * F k (l+1) + l * F (k+1) l) = 0 := by
  induction n generalizing F with
  | zero => simp [B]
  | succ n ih =>
    simp only [B]
    rw [← ih (fun k l => F k (l+1) - F (k+1) l)]
    apply B_congr
    intros
    simp only [Nat.cast_succ]
    ring

private def rise (a : ℚ) : ℕ → ℚ
  | 0 => 1
  | k+1 => rise a k * (a+k)

private theorem rise_shift (a : ℚ) (k : ℕ) : a * rise (a+1) k = rise a (k+1) := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    simp only [rise, Nat.cast_succ] at *
    linear_combination (a+1+k)*ih

private def U (a b c d e f : ℚ) (k l : ℕ) :=
  rise a k * rise b k * rise c k * rise (d+k) l * rise (e+k) l * rise (f+k) l

private def V (a u v d r s : ℚ) (k l : ℕ) :=
  rise a k * rise u k * rise v k * rise (d+k) l * rise r l * rise s l

private theorem rise_diff (t : ℚ) (l : ℕ) :
    rise (t+1) l - rise t l = l * rise (t+1) (l-1) := by
  cases l with
  | zero => simp [rise]
  | succ l =>
    rw [← rise_shift t l]
    simp [rise, Nat.cast_succ]
    ring

private def UH (a b c d e f : ℚ) (k l : ℕ) :=
  rise a k * rise b k * rise c k * rise (d+k) l * rise (e+k) l * rise (f+k+1) (l-1)

private theorem U_left (n k l : ℕ) (h : k+l=n) (a b c d e f : ℚ) :
    U a b c d e f k (l+1) - (d+n)*(e+n)*f*U a b c d e (f+1) k l =
      k * UH a b c d e f k (l+1) := by
  subst n
  simp only [U, UH, Nat.cast_add, Nat.add_sub_cancel, ← rise_shift (f+k),
    show f+1+k=f+k+1 by ring]
  simp only [rise]
  ring

private theorem U_right (k l : ℕ) (a b c d e f : ℚ) :
    a*b*c*U (a+1) (b+1) (c+1) (d+1) (e+1) (f+2) k l -
      U a b c d e f (k+1) l = l * UH a b c d e f (k+1) l := by
  simp only [U, UH, Nat.cast_succ, ← rise_shift a, ← rise_shift b, ← rise_shift c,
    show d+1+k=d+(k+1) by ring, show e+1+k=e+(k+1) by ring,
    show f+2+k=f+(k+1)+1 by ring]
  linear_combination (a * rise (a+1) k * (b * rise (b+1) k) * (c * rise (c+1) k) *
    rise (d+(k+1)) l * rise (e+(k+1)) l) * rise_diff (f+(k+1)) l

private theorem U_rec (n : ℕ) (a b c d e f : ℚ) :
    B (n+1) (U a b c d e f) =
      ((d+n)*(e+n)*f)*B n (U a b c d e (f+1)) +
      (-(a*b*c))*B n (U (a+1) (b+1) (c+1) (d+1) (e+1) (f+2)) := by
  rw [← B_linear, ← add_zero (B n _), ← B_parts n (UH a b c d e f)]
  simp only [B]
  conv_rhs => rw [← one_mul (B n _), ← one_mul (B n (fun k l => k * _ + l * _)), ← B_linear]
  apply B_congr
  intro k l h
  linear_combination U_left n k l h a b c d e f + U_right k l a b c d e f

-- The correction terms k*V(k,l+1) and l*V(k+1,l) cancel by B_parts.
private theorem V_local (n k l : ℕ) (h : k+l=n) (a u v d r s : ℚ)
    (bal : d = a+r+s+n+u+v) :
    (s-k)*V a u v d r s k (l+1) - (s+l)*V a u v d r s (k+1) l =
    ((d+n)*(r+a+n)*(s+a))*s*V a u v d r (s+1) k l -
    (a*(d-u)*(d-v))*s*V (a+1) u v (d+1) r (s+1) k l := by
  subst n
  push_cast at *
  let T := rise a k * rise u k * rise v k * rise (d+k+1) l * rise r l * rise s l
  have hY : V a u v d r s k (l+1) = T * (d+k)*(r+l)*(s+l) := by
    unfold V T
    rw [← rise_shift (d+k)]
    simp only [rise]
    ring
  have hZ : V a u v d r s (k+1) l = T*(a+k)*(u+k)*(v+k) := by
    simp only [V,T,rise,Nat.cast_succ, ← add_assoc]
    ring
  have hd : (d+(k+l))*rise (d+k) l = (d+k)*rise (d+k+1) l := by
    rw [rise_shift, rise]; ring
  have hs : s*rise (s+1) l = rise s l * (s+l) := rise_shift s l
  have ha : a*rise (a+1) k = rise a k * (a+k) := rise_shift a k
  have h0 : (d+(k+l))*s*V a u v d r (s+1) k l = T*(d+k)*(s+l) := by
    unfold V T
    linear_combination (rise a k * rise u k * rise v k * rise r l * s * rise (s+1) l)*hd +
      (rise a k * rise u k * rise v k * rise r l * (d+k)*rise (d+k+1) l)*hs
  have h1 : a*s*V (a+1) u v (d+1) r (s+1) k l = T*(a+k)*(s+l) := by
    unfold V T
    rw [show d+1+k=d+k+1 by ring]
    linear_combination (rise u k * rise v k * rise (d+k+1) l * rise r l * s * rise (s+1) l)*ha +
      (rise a k * (a+k) * rise u k * rise v k * rise (d+k+1) l * rise r l)*hs
  rw [hY,hZ]
  subst d
  linear_combination -(r+a+(k+l))*(s+a)*h0 +
    ((a+r+s+(k+l)+u+v)-u)*((a+r+s+(k+l)+u+v)-v)*h1

private theorem V_rec (n : ℕ) (a u v d r s : ℚ)
    (bal : d = a+r+s+n+u+v) (hs : 0 < s) :
    B (n+1) (V a u v d r s) =
      ((d+n)*(r+a+n)*(s+a))*B n (V a u v d r (s+1)) +
      (-(a*(d-u)*(d-v)))*B n (V (a+1) u v (d+1) r (s+1)) := by
  apply (mul_left_cancel₀ (ne_of_gt hs))
  rw [← B_linear]
  let W := V a u v d r s
  change s * B n (fun k l => W k (l+1)-W (k+1) l) = _
  rw [← sub_zero (s * B n _), ← B_parts n W, sub_eq_add_neg, ← neg_one_mul,
    ← B_linear, ← add_zero (s * B n _), ← zero_mul (B n W), ← B_linear]
  apply B_congr
  intro k l h
  dsimp only [W]
  linear_combination V_local n k l h a u v d r s bal

/-- Denominator-cleared balanced terminating Whipple transformation. The two signed
binomial sums satisfy the same recurrence in the termination index. -/
private theorem whipple (n : ℕ) (a b c d e f : ℚ)
    (bal : a+b+c+1 = d+e+f+n) (hs : a < f) :
    B n (U a b c d e f) = B n (V a (d-b) (d-c) d (e-a) (f-a)) := by
  induction n generalizing a b c d e f with
  | zero => simp [B, U, V, rise]
  | succ n ih =>
    push_cast at bal
    rw [U_rec, V_rec _ _ _ _ _ _ _ (by linarith) (by linarith),
      ih a b c d e (f+1) (by linarith) (by linarith),
      ih (a+1) (b+1) (c+1) (d+1) (e+1) (f+2) (by linarith) (by linarith)]
    simp only [add_sub_add_right_eq_sub, sub_add_cancel, sub_sub_cancel]
    ring_nf


private theorem B_sum (n : ℕ) (F : ℕ → ℕ → ℚ) :
    B n F = ∑ k ∈ range (n+1), (-1)^k * (n.choose k : ℚ) * F k (n-k) := by
  induction n generalizing F with
  | zero => simp [B]
  | succ n ih =>
    rw [B, ih]
    simp_rw [mul_sub]
    rw [sum_sub_distrib]
    conv_rhs => rw [sum_range_succ']
    simp only [Nat.choose_succ_succ, Nat.cast_add, mul_add, add_mul, sum_add_distrib,
      Nat.add_sub_add_right, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    have h : ∑ k ∈ range (n+1), (-1 : ℚ)^k * n.choose k * F k (n-k+1) =
        (∑ k ∈ range (n+1), (-1 : ℚ)^(k+1)*n.choose (k+1)*F (k+1) (n-k)) + F 0 (n+1) := by
      rw [sum_range_succ' (fun k => (-1 : ℚ)^k * n.choose k * F k (n-k+1)),
        sum_range_succ (fun k => (-1 : ℚ)^(k+1)*n.choose (k+1)*F (k+1) (n-k))]
      simp
      apply sum_congr rfl
      intro k hk
      rw [show n-(k+1)+1=n-k by have := mem_range.mp hk; omega]
    rw [h]
    simp only [pow_succ, mul_neg_one, neg_mul, sum_neg_distrib]
    ring

private def fac (n : ℕ) : ℚ := n.factorial
private theorem fac_ne (n : ℕ) : fac n ≠ 0 := by unfold fac; positivity
private theorem fac_succ (n : ℕ) : fac (n+1) = (n+1)*fac n := by
  simp [fac, Nat.factorial_succ]
private theorem qchoose (n k : ℕ) (h : k ≤ n) :
    (n.choose k : ℚ) = fac n / (fac k * fac (n-k)) := by
  apply (eq_div_iff (mul_ne_zero (fac_ne _) (fac_ne _))).2
  unfold fac
  rw [← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

private theorem rise_pos (n k : ℕ) : rise (n+1) k = fac (n+k) / fac n := by
  induction k with
  | zero => simp [rise,fac_ne]
  | succ k ih =>
    rw [rise, ih, ← Nat.add_assoc, fac_succ]
    push_cast
    ring

private theorem rise_neg (n k : ℕ) (h : k ≤ n) :
    rise (-n) k = (-1)^k * fac n / fac (n-k) := by
  induction k with
  | zero => simp [rise, fac_ne]
  | succ k ih =>
    rw [rise, ih (by omega), pow_succ, show n-k=(n-(k+1))+1 by omega, fac_succ]
    have ht : ((n-(k+1) : ℕ) : ℚ) + 1 = (n : ℚ)-k := by
      rw [Nat.cast_sub (by omega : k+1 ≤ n), Nat.cast_succ]; ring
    rw [ht]
    have hn : (n : ℚ)-k ≠ 0 := by
      have hh : (k : ℚ) < n := by exact_mod_cast (by omega : k < n)
      exact ne_of_gt (sub_pos.mpr hh)
    field_simp [fac_ne, hn]
    ring

private def scale (x j : ℕ) := fac (x+j) / (fac (x-j) * fac j ^ 3 * fac (2*j))

private theorem Ut (x j k l : ℕ) (hj : 0 < j) (hx : 2*j ≤ x) (h : k+l=j) :
    scale x j * ((-1)^k * (j.choose k : ℚ) *
      U ((j:ℚ)-x) (x+j+1) (2*j) (j+1) (j+1) j k l) =
    ((x.choose (j+k) * (x+(j+k)).choose (j+k) *
      ((j+k).choose j * (j+k+j-1).choose j * (2*j).choose (j+k)) : ℕ) : ℚ) := by
  have ha : (j:ℚ)-x = -((x-j : ℕ) : ℚ) := by rw [Nat.cast_sub (by omega : j ≤ x)]; ring
  unfold U scale
  rw [ha, rise_neg _ _ (by omega),
    show (x:ℚ)+j+1=((x+j:ℕ):ℚ)+1 by push_cast; ring,
    show 2*(j:ℚ)=((2*j-1:ℕ):ℚ)+1 by exact_mod_cast (by omega : 2*j=2*j-1+1),
    show (j:ℚ)+1+k=((j+k:ℕ):ℚ)+1 by push_cast; ring,
    show (j:ℚ)+k=((j+k-1:ℕ):ℚ)+1 by exact_mod_cast (by omega : j+k=j+k-1+1)]
  simp only [rise_pos, Nat.cast_mul]
  simp (disch := omega) only [qchoose]
  rw [show x-(j+k)=x-j-k by omega, show x+(j+k)=x+j+k by omega,
    show x+j+k-(j+k)=x by omega, show j+k-j=k by omega,
    show j+k+j-1-j=j+k-1 by omega, show j+k+j-1=2*j-1+k by omega,
    show 2*j-(j+k)=j-k by omega, show j+k+l=2*j by omega,
    show j+k-1+l=2*j-1 by omega]
  field_simp [fac_ne]
  rcases neg_one_pow_eq_or (R := ℚ) k with hh | hh <;> rw [hh] <;> ring

private theorem Vt (x j k l : ℕ) (hj : 0 < j) (hx : 2*j ≤ x) (h : k+l=j) (hk : k<j) :
    j * scale x j * ((-1)^k * (j.choose k : ℚ) *
      V ((j:ℚ)-x) (-(x:ℚ)) (1-j) (j+1) (x+1) x k l) =
    (x : ℚ) * (x+j).choose j * x.choose k * x.choose (k+j) *
      (x+(j-k)).choose (j-k) * (x+(j-k-1)).choose (j-k-1) := by
  have ha : (j:ℚ)-x = -((x-j : ℕ) : ℚ) := by rw [Nat.cast_sub (by omega : j ≤ x)]; ring
  have hb : 1-(j:ℚ) = -((j-1 : ℕ) : ℚ) := by rw [Nat.cast_sub (by omega : 1 ≤ j)]; simp
  unfold V scale
  rw [ha, hb, rise_neg _ _ (by omega), rise_neg _ _ (by omega), rise_neg _ _ (by omega),
    show (j:ℚ)+1+k=((j+k:ℕ):ℚ)+1 by push_cast; ring,
    show rise (x:ℚ) l = rise (((x-1:ℕ):ℚ)+1) l by congr 1; exact_mod_cast (by omega : x=x-1+1)]
  simp only [rise_pos]
  simp (disch := omega) only [qchoose]
  simp only [Nat.add_sub_cancel]
  rw [show x-(k+j)=x-j-k by omega, show j+k+l=2*j by omega,
    show k+j=j+k by omega, show j-1-k=j-k-1 by omega,
    show j-k=l by omega, show x-1+l=x+(l-1) by omega]
  have hf (n : ℕ) (hn : 0 < n) : fac n = (n : ℚ)*fac (n-1) := by
    conv_lhs => rw [show n=n-1+1 by omega, fac_succ]
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    simp
  field_simp [fac_ne]
  rw [hf x (by omega), hf j hj]
  rcases neg_one_pow_eq_or (R := ℚ) k with hh | hh <;> rw [hh] <;> ring


private theorem large_nat (x j : ℕ) (hj : 0 < j) (hx : 2*j ≤ x) :
    lhs (x : ℚ) j = rhs (x : ℚ) j := by
  let F := U ((j:ℚ)-x) (x+j+1) (2*j) (j+1) (j+1) j
  let G := V ((j:ℚ)-x) (-x) (1-j) (j+1) (x+1) x
  have hw : B j F = B j G := by
    have hh := whipple j ((j:ℚ)-x) (x+j+1) (2*j) (j+1) (j+1) j (by ring)
      (by have : (0:ℚ)<x := by exact_mod_cast (by omega : 0 < x)
          linarith)
    convert hh using 3 <;> ring
  let C := (j:ℚ)*(-1)^j*scale x j
  calc
    lhs (x:ℚ) j = C*B j F := by
      unfold lhs C
      rw [B_sum, ← mul_assoc, mul_assoc ((j:ℚ)*(-1)^j),
        ← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range, show Order.succ (2*j)-j=j+1 by change 2*j+1-j=j+1; omega]
      apply congrArg ((j:ℚ)*(-1)^j * ·)
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      have hh := (Ut x j k (j-k) hj hx (by have := mem_range.mp hk; omega)).symm
      simpa only [P, ← Nat.cast_add, Ring.choose_natCast, Nat.cast_mul, F] using hh
    _ = C*B j G := congrArg (C * ·) hw
    _ = rhs (x:ℚ) j := by
      have hz : rise (1-(j:ℚ)) j = 0 := by
        obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        simp [rise,Nat.cast_succ]
      unfold C rhs
      rw [B_sum, sum_range_succ]
      simp only [G,V,hz,mul_zero,zero_mul,add_zero]
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro k hk
      have ht := Vt x j k (j-k) hj hx (by have := mem_range.mp hk; omega) (mem_range.mp hk)
      simp only [P,E, ← Nat.cast_add, Ring.choose_natCast, pow_add]
      unfold V at ht
      rcases neg_one_pow_eq_or (R := ℚ) k with hs | hs <;> simp only [hs] at ht ⊢ <;>
        linear_combination ((-1:ℚ)^j)*ht

theorem row_polynomial (j : ℕ) (hj : 0 < j) : lhs (X : ℚ[X]) j = rhs X j := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun n : Fin (4*j+1) => ((2*j+n.val:ℕ):ℚ))
  · intro a b hab
    apply Fin.ext
    change ((2*j+a.val:ℕ):ℚ) = ((2*j+b.val:ℕ):ℚ) at hab
    have hh : 2*j+a.val=2*j+b.val := by exact_mod_cast hab
    omega
  · intro n
    change (evalRingHom _) _ = (evalRingHom _) _
    simpa only [map_lhs, map_rhs, coe_evalRingHom, eval_X] using
      large_nat (2*j+n.val) j hj (by omega)
  · simpa only [Fintype.card_fin] using Nat.lt_succ_of_le (max_le (deg_lhs j) (deg_rhs j hj))

/-- The two representations of a positive-index row, with the denominator cleared. -/
theorem row_identity (x : ℤ) (j : ℕ) (hj : 0 < j) :
    (j : ℤ) * ((-1)^j * ∑ k ∈ Icc j (2*j), Ring.choose x k * P x k *
      ((k.choose j * (k+j-1).choose j * (2*j).choose k : ℕ) : ℤ)) =
    x * P x j * ∑ i ∈ range j, E x i * E x (i+j) * P x (j-i) * P x (j-i-1) :=
  of_polynomial j (row_polynomial j hj) x

#print axioms row_polynomial
#print axioms row_identity

end
end OMA.S_oeis_a363984.Whipple
