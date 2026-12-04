import AperyTowerFractions
import AperyTowerSevenPromotion

namespace AperyTowerMatrix.Fractions
open Matrix Polynomial Finset AperyExpTransport AperyScaleSeven AperyBernoulli OeisA363986Part23

noncomputable def transfer (p e n : ℕ) : M ℚ := normalized (n:ℚ) (p^e-1)
private noncomputable def interior (p : ℕ) : ℤ[X] := factors ((p:ℤ[X])*X) (p-1)^2

private theorem interior_eval (p n : ℕ) :
    ev n (interior p) = factors ((p:ℚ)*n) (p-1)^2 := by
  have same (k : ℕ) : ev n (factors ((p:ℤ[X])*X) k)=factors ((p:ℚ)*n) k := by
    induction k with
    | zero => simp [factors]
    | succ k ih => rw [factors,map_mul,ih,factors]; simp [ev]
  rw [interior,map_pow,same]

private theorem interior_regular {p : ℕ} [Fact p.Prime] : Regular p (interior p) := by
  intro n
  have facts (k : ℕ) (hk : k<p) : 0<factors ((p:ℚ)*n) k ∧
      pDvdRat p 0 (factors ((p:ℚ)*n) k)⁻¹ := by
    induction k with
    | zero => simpa [factors] using And.intro (zero_lt_one : (0:ℚ)<1) (pDvdRat_of_int_zero p 1)
    | succ k ih =>
      obtain ⟨pos,h⟩ := ih (by omega)
      have cop : ¬p∣p*n+(k+1) := fun d => Nat.not_dvd_of_pos_of_lt (by omega : 0<k+1) hk
        ((Nat.dvd_add_iff_right (dvd_mul_right p n)).mpr d)
      have v := pDvdRat_inv_nat (show 0<p*n+(k+1) by omega) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr cop)
      rw [factors,_root_.mul_inv_rev]
      exact ⟨by positivity,by simpa [add_assoc] using pDvdRat_mul h v⟩
  obtain ⟨pos,h⟩ := facts (p-1) (Nat.sub_lt (Fact.out : p.Prime).pos (by decide))
  rw [interior_eval,←inv_pow]
  exact ⟨pow_ne_zero _ pos.ne',pDvdRat_pow h 2⟩

private theorem zero_transfer (p n : ℕ) : transfer p 0 n=step (n:ℚ) := by
  simp [transfer,normalized,factors,block]

private theorem zero_rep (p : ℕ) : IntegralRep p (transfer p 0) := by
  have eqn : transfer p 0 = fun n => (ev n).mapMatrix (step (X:ℤ[X])) := by
    funext n
    apply Matrix.ext
    intro i j
    rw [zero_transfer]
    change step (n:ℚ) i j=ev n (step X i j)
    fin_cases i <;> fin_cases j <;> simp [ev,step]
  rw [eqn]
  exact polynomial .. 

private theorem recursion {p : ℕ} [Fact p.Prime] (a n : ℕ) :
    ((p:ℚ)^2*ev n (interior p)) • transfer p (a+1) n = product (transfer p a) (p*n) p := by
  have reg (j : ℕ) (_ : j<p) : (p:ℚ)*n+j+1≠0 := by positivity
  have h := normalized_children p (p^a) (Fact.out : p.Prime).pos (pow_pos (Fact.out : p.Prime).pos a) (n:ℚ) reg
  have same (k : ℕ) : childTransfers (p^a) ((p:ℚ)*n) k=product (transfer p a) (p*n) k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [childTransfers,product,transfer,ih]
  simpa only [transfer,pow_succ',interior_eval,same] using h

private theorem divide_weighted {p : ℕ} (P : M ℤ[X])
    (coeff : ∀ i j d, (p:ℤ)^5 ∣ (P i j).coeff d*(p:ℤ)^d) :
    ∃ Q : M ℤ[X], ∀ n, (ev (p*n)).mapMatrix P=(p:ℚ)^5 • (ev n).mapMatrix Q := by
  have dv (i j : Fin 2) : (p:ℤ[X])^5 ∣ substNat p 0 (P i j) := by
    rw [as_sum_range_C_mul_X_pow (P i j),map_sum]
    apply Finset.dvd_sum
    intro d _
    obtain ⟨u,hu⟩ := coeff i j d
    have h := congrArg (C : ℤ →+* ℤ[X]) hu
    simp only [map_mul,map_pow,map_natCast] at h
    refine ⟨C u*X^d,?_⟩
    simp only [substNat,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X,Nat.cast_zero,add_zero,mul_pow]
    rw [←mul_assoc,h,mul_assoc]
  choose Q eqn using dv
  refine ⟨Q,?_⟩
  intro n
  apply Matrix.ext
  intro i j
  change ev (p*n) (P i j)=(p:ℚ)^5*ev n (Q i j)
  simpa only [ev_subst,Nat.add_zero,map_mul,map_pow,map_natCast] using congrArg (ev n) (eqn i j)

/-- A unit polynomial denominator at every finite precision. -/
def UnitDen (p : ℕ) (q : ℤ[X]) : Prop :=
  ∀ N, IsUnit (q.map (Int.castRingHom (ZMod (p^N))))

private theorem interior_unit_den {p : ℕ} [Fact p.Prime] : UnitDen p (interior p) := by
  intro N
  let f := mapRingHom (Int.castRingHom (ZMod (p^N)))
  have h (k : ℕ) : f (factors ((p:ℤ[X])*X) k)=factors ((p:(ZMod (p^N))[X])*X) k := by
    induction k with
    | zero => simp [factors]
    | succ k ih => rw [factors,map_mul,ih,factors]; simp [f]
  change IsUnit (f ((factors ((p:ℤ[X])*X) (p-1))^2))
  rw [map_pow,h]
  exact (interior_unit p N X).pow 2

private theorem scaled_unit_den {p : ℕ} [Fact p.Prime] {r : ℤ[X]} (hr : Regular p r) :
    UnitDen p (substNat p 0 r) := by
  intro N
  let K := ZMod (p^N)
  let f := mapRingHom (Int.castRingHom K)
  let c := r.coeff 0
  have ev0 : ev 0 r=(c:ℚ) := by simp [ev,c,coeff_zero_eq_eval_zero]
  obtain ⟨u,b,hb,hcop,eqn⟩ := (hr 0).2
  rw [ev0,pow_zero,one_mul] at eqn
  have cz : (c:ℚ) ≠ 0 := ev0 ▸ (hr 0).1
  have eqZ : c*u=(b:ℤ) := by
    exact_mod_cast (show (c:ℚ)*u=(b:ℚ) by field_simp [cz] at eqn; linarith)
  have ub := (ZMod.isUnit_iff_coprime b (p^N)).mpr (hcop.symm.pow_right N)
  have eqK := congrArg (Int.castRingHom K) eqZ
  simp only [map_mul,map_natCast,Int.coe_castRingHom] at eqK
  have uc : IsUnit (c:K) := isUnit_of_mul_isUnit_left (by rw [eqK]; exact ub : IsUnit ((c:K)*(u:K)))
  have dec := congrArg (fun P : ℤ[X] => f (substNat p 0 P)) (X_mul_divX_add r)
  simp only [map_add,map_mul] at dec
  have subX : f (substNat p 0 X)=(p:K[X])*X := by simp [f,substNat]
  have subC : f (substNat p 0 (C (r.coeff 0)))=C (c:K) := by simp [f,substNat,c,K]
  have nil : IsNilpotent ((p:K[X])*X*f (substNat p 0 r.divX)) := by
    refine ⟨N,?_⟩
    have z : (p:K)^N=0 := by rw [←Nat.cast_pow]; exact ZMod.natCast_self _
    have z' := congrArg (C : K →+* K[X]) z
    change (C : K →+* K[X]) ((↑p:K)^N) = C 0 at z'
    rw [map_pow,map_natCast,map_zero] at z'
    simp [mul_pow,z']
  change IsUnit (f (substNat p 0 r))
  rw [←dec,subX,subC]
  exact nil.isUnit_add_right_of_commute (uc.map C) (Commute.all ..)

private def AllState (p a : ℕ) : Prop :=
  IntegralRep p (transfer p a) ∧
  (∀ n i j, pDvdRat p 1 (transfer p a n i j-step (n:ℚ) i j)) ∧ ∃ q : ℤ[X], Regular p q ∧ UnitDen p q ∧ ∃ P : M ℤ[X], ∀ n,
    transfer p (a+1) n-transfer p a n=
      (p:ℚ)^(3*(a+1)) • ((ev n q)⁻¹ • (ev n).mapMatrix P)

private theorem base_all {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) : AllState p 0 := by
  obtain ⟨D,h⟩ := normalized_first_descent hp ℚ
  refine ⟨zero_rep _,by simp [zero_transfer,pDvdRat_zero],interior p,interior_regular,interior_unit_den,D,?_⟩
  intro n
  have reg := (interior_regular (p:=p) n).1
  rw [interior_eval] at reg
  have eqn := h (n:ℚ) (fun e => reg (by rw [e]; simp))
  have same : ev n=eval₂RingHom (Int.castRingHom ℚ) (n:ℚ) := by
    apply Polynomial.ringHom_ext <;> simp [ev]
  rw [zero_transfer,interior_eval,same,smul_smul]
  simpa only [transfer,Nat.zero_add,pow_one,mul_one,div_eq_mul_inv] using eqn

private theorem advance_all {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (a : ℕ) (state : AllState p a) :
    AllState p (a+1) := by
  obtain ⟨low,close,q,hq,_,P,hP⟩ := state
  let E := fun n => (ev n q)⁻¹ • (ev n).mapMatrix P
  have hE : IntegralRep p E := quotient hq P
  have high : IntegralRep p (transfer p (a+1)) := by
    have fac := scale hE ((p:ℤ)^(3*(a+1)))
    have z := add low fac
    convert z using 1
    funext n
    push_cast
    rw [←sub_eq_iff_eq_add'] 
    exact hP _
  obtain ⟨F,⟨r,hr,B,hB⟩,hF⟩ := telescope high low hE ((p:ℚ)^(3*(a+1))) hP p
  let den := interior p * substNat p 0 r
  have reg : Regular p den := reg_mul interior_regular (fun n => by rw [ev_subst]; exact hr _)
  have evden (n : ℕ) : ev n den=ev n (interior p)*ev (p*n) r := by simp [den,ev_subst]
  have lift (n : ℕ) :
      ((p:ℚ)^2*ev n den) • (transfer p (a+1+1) n-transfer p (a+1) n)=
        (p:ℚ)^(3*(a+1)) • (ev (p*n)).mapMatrix B := by
    rw [evden,show (p:ℚ)^2*(ev n (interior p)*ev (p*n) r)=ev (p*n) r*((p:ℚ)^2*ev n (interior p)) by ring,
      ←smul_smul,smul_sub,recursion,recursion,hF,smul_comm, hB]
  have current (n : ℕ) (i j : Fin 2) : pDvdRat p 1 (transfer p (a+1) n i j-step (n:ℚ) i j) := by
    have v := pDvdRat_mul (prime_power (p:=p) (3*(a+1))) (entry_integral hE n i j)
    have eqn := congrArg (fun M : M ℚ => M i j) (hP n)
    change transfer p (a+1) n i j-transfer p a n i j=(p:ℚ)^(3*(a+1))*E n i j at eqn
    rw [←eqn] at v
    convert pDvdRat_add (pDvdRat_mono (by omega : 1 ≤ 3*(a+1)+0) v) (close n i j) using 1
    ring
  have coeff : ∀ i j d, (p:ℤ)^5 ∣ (B i j).coeff d*(p:ℤ)^d := by
    by_cases seven : p=7
    · subst p
      have rep_step (n : ℕ) (i j : Fin 2) : represents 7 (step (n:ℚ) i j) (step (n:ZMod 7) i j) := by
        have r := Seven.rep_int (step (n:ℤ) i j)
        fin_cases i <;> fin_cases j <;> simpa [step] using r
      have next (n : ℕ) (i j : Fin 2) :
          pDvdRat 7 1 (transfer 7 (a+1+1) n i j-transfer 7 (a+1) n i j) := by
        have h := congrArg (fun M : M ℚ => M i j) (lift n)
        change (7:ℚ)^2*ev n den*(transfer 7 (a+1+1) n i j-transfer 7 (a+1) n i j)=
          7^(3*(a+1))*ev (7*n) (B i j) at h
        have v := pDvdRat_mul (prime_power (p:=7) (3*a+1))
          (pDvdRat_mul ((reg n).2) (pDvdRat_of_int_zero 7 ((B i j).eval ((7*n:ℕ):ℤ))))
        convert pDvdRat_mono (by omega : 1 ≤ (3*a+1)+(0+0)) v using 1
        change _ = (7:ℚ)^(3*a+1)*((ev n den)⁻¹*ev (7*n) (B i j))
        field_simp [(reg n).1]
        linear_combination (norm := ring) h/49
      apply Seven.promote_seven (a+1) B (fun n => den.eval (n:ℤ)) lift
      · intro n i j
        exact Seven.transfer_rep (current n i j) (rep_step n i j)
      · intro n i j
        apply Seven.transfer_rep _ (rep_step n i j)
        change pDvdRat 7 1 (transfer 7 (a+1+1) n i j-step (n:ℚ) i j)
        convert pDvdRat_add (next n i j) (current n i j) using 1
        ring
    · have ordinary : 11 ≤ p := by
        have prime := (Fact.out : p.Prime)
        by_contra!
        interval_cases p <;> norm_num at *
      exact promote_numerator ordinary (a+1) B (fun n => den.eval (n:ℤ))
        (fun n _ _ i j => entry_integral high n i j) (fun n _ _ => lift n)
  obtain ⟨Q,hQ⟩ := divide_weighted B coeff
  refine ⟨high,current,den,reg,fun N => by
    change IsUnit ((interior p * substNat p 0 r).map _)
    rw [Polynomial.map_mul]
    exact (interior_unit_den N).mul (scaled_unit_den hr N),Q,?_⟩
  intro n
  have eqn := lift n
  rw [hQ,smul_smul] at eqn
  apply Matrix.ext
  intro i j
  have en := congrArg (fun A : M ℚ => A i j) eqn
  simp only [Matrix.smul_apply,smul_eq_mul] at en ⊢
  have nz : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have dn := (reg n).1
  field_simp [dn]
  apply mul_left_cancel₀ (pow_ne_zero 2 nz)
  linear_combination (norm := ring) en

/-- Uniform rational-polynomial representation of the cubic matrix
difference on all natural arguments for every prime at least seven.
One pair of numerator and denominator works for all n at a given scale. -/
theorem matrix_descent {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (a : ℕ) :
    ∃ q : ℤ[X], Regular p q ∧ UnitDen p q ∧ ∃ P : M ℤ[X], ∀ n,
      transfer p (a+1) n-transfer p a n=
        (p:ℚ)^(3*(a+1)) • ((ev n q)⁻¹ • (ev n).mapMatrix P) := by
  have all (e : ℕ) : AllState p e := by
    induction e with
    | zero => exact base_all hp
    | succ e ih => exact advance_all hp e ih
  exact (all a).2.2

#print axioms matrix_descent
end AperyTowerMatrix.Fractions
