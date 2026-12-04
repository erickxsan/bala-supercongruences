import AperyTowerTraceGain

namespace AperyTowerMatrix
open Matrix Finset Fractions OeisA363986Part23 AperyBernoulli

abbrev PairedM (p k r : ℕ) (L H : M ℚ) := ∀ i j, Paired p k r (L i j) (H i j)

theorem paired_zero (p k r : ℕ) : Paired p k r 0 0 :=
  ⟨pDvdRat_zero ..,by rw [sub_self]; exact pDvdRat_zero ..⟩

theorem paired_const {p k r : ℕ} {x : ℚ} (h : pDvdRat p r x) : Paired p k r x x :=
  ⟨h,by rw [sub_self]; exact pDvdRat_zero ..⟩

theorem pairedM_mul {p k r t : ℕ} {A B C D : M ℚ} (u : PairedM p k r A B) (v : PairedM p k t C D) :
    PairedM p k (r+t) (A*C) (B*D) := fun i j =>
  paired_sum (S:=univ) (fun l _ => paired_mul (u i l) (v l j))

theorem pairedM_add {p k r : ℕ} {A B C D : M ℚ} (u : PairedM p k r A B) (v : PairedM p k r C D) :
    PairedM p k r (A+C) (B+D) := fun i j => paired_add (u i j) (v i j)

theorem pairedM_scale {p k r t : ℕ} {u v : ℚ} {A B : M ℚ} (c : Paired p k r u v) (h : PairedM p k t A B) :
    PairedM p k (r+t) (u • A) (v • B) := fun i j => paired_mul c (h i j)

variable {p : ℕ} [Fact p.Prime]

theorem transfer_gain (hp : 7≤p) (a n : ℕ) (i j : Fin 2) :
    pDvdRat p (3*(a+1)) ((transfer p (a+1) n-transfer p a n) i j) := by
  obtain ⟨q,reg,_,P,eqn⟩ := matrix_descent hp a
  rw [eqn]
  have v := pDvdRat_mul (prime_power (p:=p) (3*(a+1))) (pDvdRat_mul (reg n).2
    (pDvdRat_of_int_zero p ((P i j).eval (n:ℤ))))
  exact v

theorem transfer_integral (hp : 7≤p) (a n : ℕ) (i j : Fin 2) :
    pDvdRat p 0 (transfer p a n i j) := by
  induction a with
  | zero =>
    have e : transfer p 0 n=AperyScaleSeven.step (n:ℚ) := by simp [transfer,normalized,factors,block]
    rw [e]
    have z := pDvdRat_of_int_zero p (AperyScaleSeven.step (n:ℤ) i j)
    fin_cases i <;> fin_cases j <;> simpa [AperyScaleSeven.step] using z
  | succ a ih =>
    simpa only [Matrix.sub_apply,sub_add_cancel] using
      pDvdRat_add (pDvdRat_mono (Nat.zero_le _) (transfer_gain hp a n i j)) ih

noncomputable def digitStep (p a b j : ℕ) : M ℚ :=
  (((p*b+j+1:ℕ):ℚ)⁻¹)^2 • transfer p a (p*b+j)

noncomputable def digitPrefix (p a b : ℕ) : ℕ → M ℚ
  | 0 => 1
  | j+1 => digitStep p a b j*digitPrefix p a b j

omit [Fact p.Prime] in
private theorem digit_close {r x y : ℕ} (hd : (p:ℤ)^r∣(y:ℤ)-x) (j : ℕ) :
    (p:ℤ)^(r+1)∣((p*y+j:ℕ):ℤ)-((p*x+j:ℕ):ℤ) := by
  obtain ⟨u,hu⟩ := hd
  refine ⟨u,?_⟩
  push_cast
  rw [pow_succ']
  linear_combination (norm := ring) (p:ℤ)*hu

theorem digit_inv_pair {r x y : ℕ} (hd : (p:ℤ)^r ∣ (y:ℤ)-x) {j : ℕ} (pos : 0 < j) (lt : j < p) :
    Paired p (r+1) 0 (((p*x+j:ℕ):ℚ)⁻¹) (((p*y+j:ℕ):ℚ)⁻¹) := by
  have inv (b : ℕ) : pDvdRat p 0 (((p*b+j:ℕ):ℚ)⁻¹) := pDvdRat_inv_nat (by omega)
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (fun dv => Nat.not_dvd_of_pos_of_lt pos lt
      ((Nat.dvd_add_iff_right (dvd_mul_right p b)).mpr dv)))
  refine ⟨inv x,?_⟩
  have δ := pDvdRat_neg (pDvdRat_of_int _ (digit_close hd j))
  have z := pDvdRat_mul δ (pDvdRat_mul (inv x) (inv y))
  simp only [Int.cast_sub,Int.cast_natCast,Nat.add_zero,Nat.zero_add] at z ⊢
  convert z using 1
  have nx : ((p*x+j:ℕ):ℚ)≠0 := by exact_mod_cast (by omega : p*x+j≠0)
  have ny : ((p*y+j:ℕ):ℚ)≠0 := by exact_mod_cast (by omega : p*y+j≠0)
  field_simp
  <;> ring

private theorem step_pair (hp : 7≤p) (a : ℕ) {r x y : ℕ} (hd : (p:ℤ)^r∣(y:ℤ)-x)
    {j : ℕ} (lt : j+1 < p) :
    PairedM p (r+1) 0 (digitStep p a x j) (digitStep p a y j) ∧
    PairedM p (r+1) (3*(a+1)) (digitStep p (a+1) x j-digitStep p a x j)
      (digitStep p (a+1) y j-digitStep p a y j) := by
  have c := digit_inv_pair hd (Nat.succ_pos j) lt
  have sq := paired_mul c c
  simp only [Nat.zero_add,←pow_two,Nat.succ_eq_add_one,←Nat.add_assoc] at sq
  have d := digit_close hd j
  constructor
  · apply pairedM_scale (t:=0) sq
    intro i l
    refine ⟨transfer_integral hp ..,?_⟩
    simpa only [Int.cast_natCast,Nat.zero_add,transfer] using lipschitz hp a (r+1) _ _ d i l
  · unfold digitStep
    rw [←smul_sub,←smul_sub]
    have t : PairedM p (r+1) (3*(a+1)) (transfer p (a+1) (p*x+j)-transfer p a (p*x+j))
        (transfer p (a+1) (p*y+j)-transfer p a (p*y+j)) := by
      intro i l
      refine ⟨transfer_gain hp ..,?_⟩
      simpa only [Int.cast_natCast,Matrix.sub_apply,transfer] using relative_lipschitz hp a (r+1) _ _ d i l
    simpa only [Nat.zero_add] using pairedM_scale sq t

/-- Each proper digit prefix preserves integrality at both parent arguments.
Its change of scale gains 3(a+1) digits, plus one more digit and the
valuation of the distance between parents in its divided difference. -/
theorem prefix_pair (hp : 7≤p) (a : ℕ) {r x y : ℕ} (hd : (p:ℤ)^r∣(y:ℤ)-x)
    (j : ℕ) (lt : j < p) :
    PairedM p (r+1) 0 (digitPrefix p a x j) (digitPrefix p a y j) ∧
    PairedM p (r+1) (3*(a+1)) (digitPrefix p (a+1) x j-digitPrefix p a x j)
      (digitPrefix p (a+1) y j-digitPrefix p a y j) := by
  induction j with
  | zero =>
    constructor
    · intro i l
      apply paired_const
      by_cases h : i=l
      · simpa [digitPrefix,Matrix.one_apply,h] using pDvdRat_of_int_zero p 1
      · simpa [digitPrefix,Matrix.one_apply,h] using pDvdRat_zero p 0
    · intro i l; simpa [digitPrefix] using paired_zero p (r+1) (3*(a+1))
  | succ j ih =>
    obtain ⟨lo,delta⟩ := ih (by omega)
    obtain ⟨step,sd⟩ := step_pair hp a hd lt
    have hi := (step_pair hp (a+1) hd lt).1
    constructor
    · exact pairedM_mul step lo
    · have diff (b : ℕ) : digitPrefix p (a+1) b (j+1)-digitPrefix p a b (j+1)=
          digitStep p (a+1) b j*(digitPrefix p (a+1) b j-digitPrefix p a b j)+
          (digitStep p (a+1) b j-digitStep p a b j)*digitPrefix p a b j := by
        rw [digitPrefix,digitPrefix,Matrix.mul_sub,Matrix.sub_mul]
        abel
      rw [diff,diff]
      exact pairedM_add (by simpa only [Nat.zero_add] using pairedM_mul hi delta)
        (by simpa only [Nat.add_zero] using pairedM_mul sd lo)

#print axioms prefix_pair
end AperyTowerMatrix
