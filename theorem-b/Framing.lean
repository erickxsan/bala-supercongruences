import Foundations

-- FramingCalculus

/-! Formal Euler-derivative rules adapted from the local proof of OEIS A372215. -/
namespace A372214.Framing
open PowerSeries Finset A372214.Cyclotomic
noncomputable section
variable {R : Type*} [CommRing R]
@[simp] theorem coeff_theta (A : R⟦X⟧) (n : ℕ) : coeff n (theta A) = n * coeff n A := by
  simp [theta]

theorem theta_add (A B : R⟦X⟧) : theta (A + B) = theta A + theta B := by
  ext n; simp [mul_add]

theorem theta_sub (A B : R⟦X⟧) : theta (A - B) = theta A - theta B := by
  ext n; simp [mul_sub]

theorem theta_smul (c : R) (A : R⟦X⟧) : theta (c • A) = c • theta A := by
  ext n; simp; ring

theorem theta_sum {ι : Type*} (s : Finset ι) (f : ι → R⟦X⟧) :
    theta (∑ i ∈ s, f i) = ∑ i ∈ s, theta (f i) := by
  ext n; simp [Finset.mul_sum]

theorem theta_C (c : R) : theta (C c) = 0 := by
  ext n; simp only [coeff_theta, coeff_C, map_zero]; split_ifs with h <;> simp [h]

theorem theta_one : theta (1 : R⟦X⟧) = 0 := by
  simpa using theta_C (R := R) 1

theorem theta_X : theta (X : R⟦X⟧) = X := by
  ext n; simp only [coeff_theta, coeff_X]; split_ifs with h <;> simp [h]

theorem theta_mul (A B : R⟦X⟧) : theta (A * B) = theta A * B + A * theta B := by
  ext n
  simp only [coeff_theta, map_add, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx]; push_cast; ring

theorem theta_pow (A : R⟦X⟧) (n : ℕ) :
    theta (A ^ (n + 1)) = ((n + 1 : ℕ) : R⟦X⟧) * A ^ n * theta A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, theta_mul, ih]; push_cast; ring

theorem theta_expand (A : R⟦X⟧) :
    ∀ (p : ℕ) (hp : p ≠ 0), theta (expand p hp A) = (p : R⟦X⟧) * expand p hp (theta A) := by
  intro p hp
  ext n
  rw [coeff_theta, coeff_expand, ← map_natCast (C (R := R)), coeff_C_mul, coeff_expand]
  split_ifs with h
  · rw [coeff_theta]
    obtain ⟨m, rfl⟩ := h
    rw [Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hp)]
    push_cast; ring
  · ring

def HasLD (u : R⟦X⟧ˣ) (L : R⟦X⟧) : Prop := theta (u : R⟦X⟧) = L * u

theorem HasLD.congr {u : R⟦X⟧ˣ} {L M : R⟦X⟧} (hu : HasLD u L) (h : L = M) : HasLD u M :=
  h ▸ hu

theorem HasLD.mul {u v : R⟦X⟧ˣ} {L M : R⟦X⟧} (hu : HasLD u L) (hv : HasLD v M) :
    HasLD (u * v) (L + M) := by
  unfold HasLD at hu hv ⊢
  rw [Units.val_mul, theta_mul, hu, hv]; ring

theorem HasLD.inv {u : R⟦X⟧ˣ} {L : R⟦X⟧} (hu : HasLD u L) : HasLD u⁻¹ (-L) := by
  unfold HasLD at hu ⊢
  have h1 : theta ((u : R⟦X⟧) * ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) = 0 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, theta_one]
  rw [theta_mul, hu] at h1
  have h2 : (u : R⟦X⟧) * (theta ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) + L * ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) = 0 := by
    linear_combination h1
  have h3 := congrArg (((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * ·) h2
  simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_zero] at h3
  linear_combination h3

theorem HasLD.pow {u : R⟦X⟧ˣ} {L : R⟦X⟧} (hu : HasLD u L) (n : ℕ) :
    HasLD (u ^ n) ((n : R⟦X⟧) * L) := by
  induction n with
  | zero => simp [HasLD, theta_one]
  | succ n ih =>
    rw [pow_succ]
    refine (ih.mul hu).congr ?_
    push_cast; ring

theorem HasLD.zpow {u : R⟦X⟧ˣ} {L : R⟦X⟧} (hu : HasLD u L) (k : ℤ) :
    HasLD (u ^ k) ((k : R⟦X⟧) * L) := by
  cases k with
  | ofNat n => simpa using hu.pow n
  | negSucc n =>
    rw [zpow_negSucc, pow_succ]
    refine (((hu.pow n).mul hu).inv).congr ?_
    push_cast; ring

noncomputable def exU (p : ℕ) (hp : p ≠ 0) : R⟦X⟧ˣ →* R⟦X⟧ˣ :=
  Units.map (expand p hp).toRingHom.toMonoidHom

@[simp] theorem val_exU (p : ℕ) (hp : p ≠ 0) (u : R⟦X⟧ˣ) :
    ((exU p hp u : R⟦X⟧ˣ) : R⟦X⟧) = expand p hp u := rfl

theorem HasLD.expand (p : ℕ) (hp : p ≠ 0) {u : R⟦X⟧ˣ} {L : R⟦X⟧} (hu : HasLD u L) :
    HasLD (exU p hp u) ((p : R⟦X⟧) * PowerSeries.expand p hp L) := by
  unfold HasLD at hu ⊢
  rw [val_exU, theta_expand _ p hp, hu, map_mul]; ring


lemma theta_deriv (F : PowerSeries R) : theta F=X*derivative R F := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply,theta,constantCoeff_X]
  | succ n =>
    rw [coeff_theta,←pow_one (X : PowerSeries R),coeff_X_pow_mul',if_pos (by omega)]
    simp [coeff_derivative,mul_comm]

lemma cc_subst_eq {t : PowerSeries R} (ht : constantCoeff t=0) (F : PowerSeries R) :
    constantCoeff (subst t F)=constantCoeff F := by
  have hg : HasSubst t := HasSubst.of_constantCoeff_zero ht
  have h := constantCoeff_subst_eq_zero (show MvPowerSeries.constantCoeff t=0 from ht)
    (F-C (constantCoeff F)) (by simp)
  change constantCoeff (subst t (F-C (constantCoeff F)))=0 at h
  rw [subst_sub hg,subst_C,map_sub] at h
  change constantCoeff (subst t F) - constantCoeff (C (constantCoeff F)) = 0 at h
  simpa using sub_eq_zero.mp h

lemma subst_const {t : PowerSeries R} (_ht : HasSubst t) (c : R) :
    subst t (C c)=C c := by
  exact PowerSeries.subst_C c

lemma theta_eq_zero [IsDomain R] [CharZero R] {F : PowerSeries R} (h : theta F=0) :
    F=C (constantCoeff F) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have hn := congrArg (coeff (n+1)) h
    simp only [coeff_theta,map_zero,mul_eq_zero] at hn
    simpa using hn.resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

lemma ld_unique [IsDomain R] [CharZero R] {u v : (PowerSeries R)ˣ} {L : PowerSeries R}
    (hu : HasLD u L) (hv : HasLD v L) (hc : constantCoeff (u:PowerSeries R)=constantCoeff (v:PowerSeries R)) :
    u=v := by
  have hld := hu.mul hv.inv
  have hzero : theta ((u*v⁻¹ : (PowerSeries R)ˣ):PowerSeries R)=0 := by
    simpa [HasLD] using hld
  have eq := theta_eq_zero hzero
  have hone : constantCoeff ((u*v⁻¹ : (PowerSeries R)ˣ):PowerSeries R)=1 := by
    rw [Units.val_mul,map_mul,hc,←map_mul,v.mul_inv,map_one]
  rw [hone,map_one] at eq
  apply mul_right_cancel (b:=v⁻¹)
  apply Units.ext
  simpa using eq

end
end A372214.Framing

-- FramingResidue

namespace A372214.Framing
open PowerSeries Finset A372214.Cyclotomic
noncomputable section
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
/-- Finite truncation, from the local A372215 proof. -/
lemma trunc_eq {R : Type*} [CommRing R] (A : R⟦X⟧) (N : ℕ) :
    ∃ Rr : R⟦X⟧, A = (∑ i ∈ range (N + 1), C (coeff i A) * X ^ i) + X ^ (N + 1) * Rr := by
  refine ⟨PowerSeries.mk fun k => coeff (k + (N + 1)) A, ?_⟩
  ext n
  rw [map_add, map_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hn : n < N + 1
  · have hzero : coeff n (X ^ (N + 1) * PowerSeries.mk fun k => coeff (k + (N + 1)) A) = 0 :=
      (X_pow_dvd_iff.mp (dvd_mul_right _ _)) n hn
    rw [hzero, add_zero, Finset.sum_eq_single n]
    · simp
    · intro i _ hne; simp [Ne.symm hne]
    · intro hnot; exfalso; exact hnot (mem_range.mpr hn)
  · have hge : N + 1 ≤ n := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hc : coeff (N + 1 + k) (X ^ (N + 1) * PowerSeries.mk fun m => coeff (m + (N + 1)) A) =
        coeff (k + (N + 1)) A := by
      rw [coeff_mul]
      have hsingle : ∀ x ∈ antidiagonal (N + 1 + k),
          x ≠ (N + 1, k) → coeff x.1 (X ^ (N + 1) : R⟦X⟧) *
            coeff x.2 (PowerSeries.mk fun m => coeff (m + (N + 1)) A) = 0 := by
        intro x hx hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [coeff_X_pow]
        split_ifs with h1
        · exfalso; apply hne; ext <;> [exact h1; omega]
        · ring
      rw [Finset.sum_eq_single (N + 1, k) (fun x hx hne => hsingle x hx hne) (by
        intro hnot; exfalso; apply hnot
        rw [Finset.HasAntidiagonal.mem_antidiagonal])]
      simp [coeff_X_pow]
    have hsum0 : (∑ i ∈ range (N + 1), if N + 1 + k = i then coeff i A else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [mem_range] at hi
      simp [show N + 1 + k ≠ i by omega]
    rw [hsum0, zero_add, hc, add_comm k (N + 1)]


lemma substitute_coeff (U : (PowerSeries R)ˣ) (b t F : (PowerSeries R)) (n : ℕ) (hu : HasLD U b)
    (h0 : constantCoeff t=0) (hb : constantCoeff b=0) (he : t*(U:(PowerSeries R))=X) :
    coeff n (subst t F*((U:(PowerSeries R))^n*(1-b)))=coeff n F := by
  let ht : HasSubst t := HasSubst.of_constantCoeff_zero h0
  let g := substAlgHom (R:=R) ht
  let W := (U:(PowerSeries R))^n*(1-b)
  obtain ⟨T,hT⟩ := trunc_eq F n
  have hgp : g X=t := substAlgHom_X ht
  have hgc (r:R) : g (C r)=C r := by
    dsimp only [g]; rw [coe_substAlgHom]; exact subst_C r
  have hterm (i : ℕ) (hi : i≤n) :
      coeff n (g (C (coeff i F)*X^i)*W)=if i=n then coeff n F else 0 := by
    rw [map_mul g,hgc,map_pow g,hgp,mul_assoc,coeff_C_mul]
    have hh : t^i*W=X^i*((U:(PowerSeries R))^(n-i)*(1-b)) := by
      dsimp only [W]
      conv_lhs => rw [show n=i+(n-i) by omega,pow_add]
      rw [←he,mul_pow]
      ring
    rw [hh,coeff_X_pow_mul',if_pos hi]
    by_cases h : i=n
    · subst i; simp [hb]
    · rw [if_neg h]
      suffices coeff (n-i) ((U:(PowerSeries R))^(n-i)*(1-b))=0 by rw [this,mul_zero]
      have hld := hu.pow (n-i)
      have eq := congrArg (coeff (n-i)) hld
      change coeff (n-i) (theta ((U:(PowerSeries R))^(n-i)))=coeff (n-i) (((n-i:ℕ):(PowerSeries R))*b*(U:(PowerSeries R))^(n-i)) at eq
      rw [coeff_theta,←map_natCast (C (R:=R)),mul_assoc,coeff_C_mul] at eq
      have hn : ((n-i:ℕ):R)≠0 := Nat.cast_ne_zero.mpr (by omega)
      have hc := mul_left_cancel₀ hn eq
      rw [mul_sub,mul_one,mul_comm _ b,map_sub,hc,sub_self]
  rw [←coe_substAlgHom (R:=R) ht]
  change coeff n (g F*W)=_
  have htail : coeff n (g (X^(n+1)*T)*W)=0 := by
    apply (X_pow_dvd_iff.mp _) n (by omega : n<n+1)
    rw [map_mul,map_pow,hgp]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_iff.mpr h0) _) _) _
  conv_lhs => rw [hT,map_add,add_mul,map_add,htail,add_zero,map_sum,sum_mul,map_sum]
  rw [sum_congr rfl (fun i hi => hterm i (by have := mem_range.mp hi; omega))]
  simp

lemma framed_ld_coeff (U V : (PowerSeries R)ˣ) (b c t : (PowerSeries R)) (hU : HasLD U b) (hV : HasLD V c)
    (ht0 : constantCoeff t=0) (hb0 : constantCoeff b=0)
    (ht : t*(U:(PowerSeries R))=X) (hVt : subst t (V:(PowerSeries R))=U) (n : ℕ) (hn : 0<n) :
    coeff n c=coeff n ((U:(PowerSeries R))^n) := by
  let hs := HasSubst.of_constantCoeff_zero' ht0
  have he := congrArg theta ht
  rw [theta_mul,hU,theta_X,←ht] at he
  have htd : theta t=t*(1-b) := by
    apply U.isUnit.mul_left_cancel
    linear_combination he
  have hc := congrArg (subst t) hV
  rw [theta_deriv,subst_mul hs,subst_X hs,subst_mul hs,hVt] at hc
  have he' := congrArg (derivative R) hVt
  rw [derivative_subst hs] at he'
  have hb' : b=(subst t c)*(1-b) := by
    apply U.isUnit.mul_right_cancel
    calc
      b*(U:(PowerSeries R))=X*derivative R (U:(PowerSeries R)) := hU.symm.trans (theta_deriv _)
      _=theta t * subst t (derivative R (V:(PowerSeries R))) := by rw [←he',theta_deriv]; ring
      _=subst t c*(1-b)*(U:(PowerSeries R)) := by rw [htd]; linear_combination (1-b)*hc
  rw [←substitute_coeff U b t c n hU ht0 hb0 ht]
  rw [show subst t c*((U:(PowerSeries R))^n*(1-b))=((subst t c)*(1-b))*(U:(PowerSeries R))^n by ring,←hb']
  have eq := congrArg (coeff n) (hU.pow n)
  change coeff n (theta ((U:(PowerSeries R))^n))=coeff n ((n:(PowerSeries R))*b*(U:(PowerSeries R))^n) at eq
  rw [coeff_theta,←map_natCast (C (R:=R)),mul_assoc,coeff_C_mul] at eq
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') eq).symm

end
end A372214.Framing

-- IntegralExponential

namespace A372214.Primitive
open PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma unit_of_not_dvd {k : ℕ} (hk : ¬p∣k) : IsUnit (k:ℤ_[p]) := by
  by_contra h
  obtain ⟨w,hw⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp h)
  have hm := congrArg PadicInt.toZMod hw
  simp only [map_natCast,map_mul,ZMod.natCast_self,zero_mul] at hm
  exact hk ((ZMod.natCast_eq_zero_iff ..).mp hm)

lemma factorial_divides (hp : 5≤p) (N : ℤ_[p]) (hN : (p:ℤ_[p])∣N) (j : ℕ) :
    (((j+2).factorial:ℕ):ℤ_[p]) ∣ N^j := by
  let k := (j+2).factorial
  let v := padicValNat p k
  have hk : k≠0 := Nat.factorial_ne_zero _
  obtain ⟨u,hu⟩ := (pow_padicValNat_dvd (p:=p) (n:=k))
  have hunit : ¬p∣u := by
    intro hd
    apply pow_succ_padicValNat_not_dvd hk (p:=p)
    rw [pow_succ]
    exact (Nat.mul_dvd_mul_left _ hd).trans (dvd_of_eq hu.symm)
  have hval := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (n:=j+2) (by omega)
  have hb := Nat.mul_le_mul_right (padicValNat p k) (show 4≤p-1 by omega)
  have hv : v≤j := by dsimp [v,k] at *; omega
  have hcast : (k:ℤ_[p])=(p:ℤ_[p])^v*(u:ℤ_[p]) := by exact_mod_cast hu
  change (k:ℤ_[p]) ∣ _
  rw [hcast]
  have h : (p:ℤ_[p])^v∣N^j := (pow_dvd_pow _ hv).trans (pow_dvd_pow_of_dvd hN _)
  obtain ⟨t,ht⟩ := h
  let uU := (unit_of_not_dvd hunit).unit
  refine ⟨↑uU⁻¹*t,?_⟩
  change N^j=(p:ℤ_[p])^v*↑uU*(↑uU⁻¹*t)
  simp [mul_assoc,←mul_assoc (uU:ℤ_[p]),ht]

def expTail (hp : 5≤p) (N : ℤ_[p]) (hN : (p:ℤ_[p])∣N) (j : ℕ) : ℤ_[p] :=
  (factorial_divides hp N hN j).choose

def expCoeff (hp : 5≤p) (N : ℤ_[p]) (hN : (p:ℤ_[p])∣N) : ℕ → ℤ_[p]
  | 0 => 1
  | 1 => N
  | j+2 => N^2*expTail hp N hN j

lemma factorial_mul_coeff (hp : 5≤p) (N : ℤ_[p]) (hN : (p:ℤ_[p])∣N) (k : ℕ) :
    (k.factorial:ℤ_[p])*expCoeff hp N hN k = N^k := by
  match k with
  | 0 | 1 => simp [expCoeff]
  | j+2 =>
    have h := (factorial_divides hp N hN j).choose_spec
    change N^j = _ * expTail hp N hN j at h
    rw [pow_add,h]
    simp [expCoeff]
    ring

def smallExp (hp : 5≤p) (N : ℤ_[p]) (hN : (p:ℤ_[p])∣N) : PowerSeries ℤ_[p] :=
  mk (expCoeff hp N hN)

theorem deriv_smallExp (hp : 5≤p) (N : ℤ_[p]) (hN : (p:ℤ_[p])∣N) :
    derivative _ (smallExp hp N hN)=C N*smallExp hp N hN := by
  ext k
  simp only [coeff_derivative,smallExp,coeff_mk,coeff_C_mul]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) :
      (k.factorial:ℤ_[p])≠0)
  have hs := factorial_mul_coeff hp N hN (k+1)
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ] at hs
  have h := factorial_mul_coeff hp N hN k
  push_cast at hs
  linear_combination hs-N*h

theorem expand_smallExp (hp : 5≤p) (N : ℤ_[p]) (hN : (p:ℤ_[p])∣N) :
    smallExp hp N hN = 1+C N*X+C (N^2)*(X^2*mk (expTail hp N hN)) := by
  ext k
  match k with
  | 0 => simp [smallExp,expCoeff,constantCoeff_X]
  | 1 => simp [smallExp,expCoeff,coeff_X_pow_mul',coeff_one_mul]
  | k+2 => simp [-map_pow,smallExp,expCoeff,coeff_X_pow_mul',coeff_one]

end
end A372214.Primitive

-- QuadraticDiagonal

namespace A372214.Framing
open PowerSeries A372214.Cyclotomic A372214.Primitive
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def Bounded (U : (PowerSeries (ℤ_[p]))ˣ) : Prop :=
  ∃ b A : (PowerSeries (ℤ_[p])), HasLD U b ∧ theta (theta A) = b-expand p (Fact.out : p.Prime).ne_zero b

lemma datum_of_coeff {U : (PowerSeries (ℤ_[p]))ˣ} {b : (PowerSeries (ℤ_[p]))} (h : HasLD U b)
    (hd : ∀ M : ℕ, 0<M → ((p*M:ℕ):(ℤ_[p]))^2 ∣ coeff (p*M) b - coeff M b) : Bounded U := by
  let F := b-expand p (Fact.out : p.Prime).ne_zero b
  have div (n : ℕ) : (n:(ℤ_[p]))^2 ∣ coeff n F := by
    simp only [F,map_sub,coeff_expand]
    by_cases hen : p∣n
    · obtain ⟨k,rfl⟩ := hen
      rw [if_pos (dvd_mul_right p k),Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
      rcases Nat.eq_zero_or_pos k with rfl|hk
      · simp
      · exact hd _ hk
    · exact ((unit_of_not_dvd hen).pow 2).dvd
  refine ⟨b,mk fun n => (div n).choose,h,?_⟩
  ext n
  simp only [coeff_theta,coeff_mk]
  simpa [F,pow_two,mul_assoc] using (div n).choose_spec.symm

lemma bounded_mul {U V : (PowerSeries (ℤ_[p]))ˣ} (hU : Bounded U) (hV : Bounded V) : Bounded (U*V) := by
  obtain ⟨b,A,hu,ha⟩ := hU
  obtain ⟨c,B,hv,hb⟩ := hV
  refine ⟨b+c,A+B,hu.mul hv,?_⟩
  rw [theta_add,theta_add,ha,hb,map_add]; ring

lemma exp_subst_ld (hp : 5≤p) (N : (ℤ_[p])) (hN : (p:(ℤ_[p]))∣N) (L : (PowerSeries (ℤ_[p]))) (hc : constantCoeff L=0) :
    theta (subst L (smallExp hp N hN))=C N*theta L*subst L (smallExp hp N hN) := by
  have ht : HasSubst L := HasSubst.of_constantCoeff_zero hc
  rw [theta_deriv,derivative_subst ht,deriv_smallExp,subst_mul ht,subst_const ht,theta_deriv]
  ring

theorem diagonal {U : (PowerSeries (ℤ_[p]))ˣ} (hp : 5≤p) (hU : Bounded U) (hc : constantCoeff (U:(PowerSeries (ℤ_[p])))=1) (M : ℕ) :
    ((p*M:ℕ):(ℤ_[p]))^2 ∣ coeff (p*M) ((U:(PowerSeries (ℤ_[p])))^(p*M))-coeff M ((U:(PowerSeries (ℤ_[p])))^M) := by
  obtain ⟨b,A,hu,ha⟩ := hU
  let n := p*M
  let N : (ℤ_[p]) := n
  have hN : (p:(ℤ_[p]))∣N := by dsimp [N,n]; simp
  let L := theta A
  have hl0 : constantCoeff L=0 := by rw [←coeff_zero_eq_constantCoeff_apply]; simp [L]
  let ht : HasSubst L := HasSubst.of_constantCoeff_zero hl0
  let S := subst L (smallExp hp N hN)
  have hs0 : constantCoeff S=1 := by rw [cc_subst_eq hl0]; simp [smallExp,expCoeff,←coeff_zero_eq_constantCoeff_apply]
  let sU := (isUnit_iff_constantCoeff.mpr (hs0 ▸ isUnit_one) : IsUnit S).unit
  have hs : HasLD sU (C N*theta L) := exp_subst_ld hp N hN L hl0
  let P := (exU p (Fact.out : p.Prime).ne_zero U)^M
  have hP : HasLD P (C N*expand p (Fact.out : p.Prime).ne_zero b) := by
    have := (hu.expand p (Fact.out : p.Prime).ne_zero).pow M
    convert this using 1
    simp [N,n]; ring
  have big : U^n=P*sU := by
    apply ld_unique (hu.pow n) ((hP.mul hs).congr ?_)
    · simp only [Units.val_pow_eq_pow_val,Units.val_mul,map_mul,map_pow,hc,one_pow]
      change _ = constantCoeff ((expand p (Fact.out : p.Prime).ne_zero (U:(PowerSeries (ℤ_[p]))))^M) * constantCoeff S
      rw [map_pow]
      rw [hs0,←coeff_zero_eq_constantCoeff_apply,coeff_expand,if_pos (dvd_zero _),Nat.zero_div,
        coeff_zero_eq_constantCoeff_apply,hc,one_pow,one_mul]
    · change C N*_+C N*theta (theta A)=_
      rw [ha]
      simp [N]; ring
  have eq : (U:(PowerSeries (ℤ_[p])))^n = (P:(PowerSeries (ℤ_[p])))*S := congrArg Units.val big
  have extP : (P:(PowerSeries (ℤ_[p])))=expand p (Fact.out : p.Prime).ne_zero ((U:(PowerSeries (ℤ_[p])))^M) := by
    simp [P]
  have hpcoeff : coeff n (P:(PowerSeries (ℤ_[p])))=coeff M ((U:(PowerSeries (ℤ_[p])))^M) := by
    rw [extP,coeff_expand,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
  have hex : ∃ T : (PowerSeries (ℤ_[p])), S=1+C N*L+C (N^2)*T := by
    refine ⟨subst L (X^2*mk (expTail hp N hN)),?_⟩
    dsimp only [S]
    rw [expand_smallExp,←coe_substAlgHom ht]
    simp only [map_add,map_one,map_mul,substAlgHom_X,coe_substAlgHom,subst_const ht]
  obtain ⟨T,hT⟩ := hex
  change N^2 ∣ coeff n ((U:(PowerSeries (ℤ_[p])))^n)-coeff M ((U:(PowerSeries (ℤ_[p])))^M)
  rw [eq,hT,←hpcoeff]
  have parts := congrArg (coeff n) (theta_mul (P:(PowerSeries (ℤ_[p]))) A)
  have hpder : theta (P:(PowerSeries (ℤ_[p])))=C N*expand p (Fact.out : p.Prime).ne_zero b*(P:(PowerSeries (ℤ_[p]))) := hP
  rw [hpder,coeff_theta,map_add] at parts
  refine ⟨coeff n ((P:(PowerSeries (ℤ_[p])))*A)-coeff n (expand p (Fact.out : p.Prime).ne_zero b*(P:(PowerSeries (ℤ_[p])))*A)+coeff n ((P:(PowerSeries (ℤ_[p])))*T),?_⟩
  rw [show (P:(PowerSeries (ℤ_[p])))*(1+C N*L+C (N^2)*T)=(P:(PowerSeries (ℤ_[p])))+C N*((P:(PowerSeries (ℤ_[p])))*L)+C (N^2)*((P:(PowerSeries (ℤ_[p])))*T) by ring,
    map_add,map_add,coeff_C_mul,coeff_C_mul]
  rw [show C N*expand p (Fact.out : p.Prime).ne_zero b*(P:(PowerSeries (ℤ_[p])))*A=C N*(expand p (Fact.out : p.Prime).ne_zero b*(P:(PowerSeries (ℤ_[p])))*A) by ring, coeff_C_mul] at parts
  change N*_= _ + coeff n ((P:(PowerSeries (ℤ_[p])))*L) at parts
  linear_combination -N*parts

end
end A372214.Framing

-- QuadraticFraming

namespace A372214.Framing
open PowerSeries A372214.Cyclotomic A372214.Primitive
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def ld {R : Type*} [CommRing R] (U : (PowerSeries R)ˣ) : PowerSeries R :=
  theta (U:PowerSeries R)*(↑U⁻¹:PowerSeries R)

lemma has_ld {R : Type*} [CommRing R] (U : (PowerSeries R)ˣ) : HasLD U (ld U) := by
  simp [HasLD,ld,mul_assoc]

lemma ld_unique_value {R : Type*} [CommRing R] (U : (PowerSeries R)ˣ) {b : PowerSeries R}
    (h : HasLD U b) : b=ld U := by
  apply U.isUnit.mul_right_cancel
  exact h.symm.trans (has_ld U)

lemma cc_ld (U : (PowerSeries (ℤ_[p]))ˣ) : constantCoeff (ld U)=0 := by
  rw [ld,map_mul,←coeff_zero_eq_constantCoeff_apply,coeff_theta]; simp

lemma bounded_inverse {U : (PowerSeries (ℤ_[p]))ˣ} (h : Bounded U) : Bounded U⁻¹ := by
  obtain ⟨b,A,hu,ha⟩ := h
  have neg (F : (PowerSeries (ℤ_[p]))) : theta (-F) = -theta F := by ext n; simp
  exact ⟨-b,-A,hu.inv,by rw [neg,neg,ha,map_neg]; ring⟩

lemma bounded_sqrt (hp : 5≤p) {U : (PowerSeries (ℤ_[p]))ˣ} (h : Bounded (U^2)) : Bounded U := by
  obtain ⟨b,A,hb,ha⟩ := h
  let t := (unit_of_not_dvd (show ¬p∣2 by intro h; have := Nat.le_of_dvd (by decide : 0<2) h; omega)).unit
  have ht : (t:(ℤ_[p]))=2 := rfl
  have hld := (has_ld U).pow 2
  have he : b = 2*ld U := (ld_unique_value _ hb).trans (ld_unique_value _ hld).symm
  have scale (F : (PowerSeries (ℤ_[p]))) : theta (C (↑t⁻¹:(ℤ_[p]))*F)=C (↑t⁻¹:(ℤ_[p]))*theta F := by
    rw [theta_mul,theta_C,zero_mul,zero_add]
  have hi : C (↑t⁻¹:(ℤ_[p]))*2 = (1:(PowerSeries (ℤ_[p]))) := by
    rw [←map_ofNat (C (R:=(ℤ_[p]))) 2, ←ht,←map_mul,t.inv_mul,map_one]
  refine ⟨ld U,C (↑t⁻¹:(ℤ_[p]))*A,has_ld U,?_⟩
  rw [scale,scale,ha,he,map_mul,map_ofNat,mul_sub,←mul_assoc,←mul_assoc,hi,one_mul,one_mul]

lemma frame {U V : (PowerSeries (ℤ_[p]))ˣ} (hp : 5≤p) (hU : Bounded U) (hc : constantCoeff (U:(PowerSeries (ℤ_[p])))=1)
    (t : (PowerSeries (ℤ_[p]))) (ht : constantCoeff t=0) (hx : t*(U:(PowerSeries (ℤ_[p])))=X) (hv : subst t (V:(PowerSeries (ℤ_[p])))=U) :
    Bounded V := by
  apply datum_of_coeff (has_ld V)
  intro M hM
  rw [framed_ld_coeff U V _ _ _ (has_ld U) (has_ld V) ht (cc_ld U) hx hv _ (Nat.mul_pos (Fact.out : p.Prime).pos hM),
    framed_ld_coeff U V _ _ _ (has_ld U) (has_ld V) ht (cc_ld U) hx hv _ hM]
  exact diagonal hp hU hc M

def cycloUnit (a : ℕ) (ha : 0<a) : (PowerSeries (ℤ_[p]))ˣ :=
  (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff (1-(X:(PowerSeries (ℤ_[p])))^a)) by
    simp [constantCoeff_X,zero_pow ha.ne'])).unit

lemma bounded_cyclo (a : ℕ) (ha : 0<a) (hcop : Nat.Coprime a p) :
    Bounded (cycloUnit a ha : (PowerSeries (ℤ_[p]))ˣ) := by
  let b : (PowerSeries (ℤ_[p])) := mk fun k => if 0<k ∧ a∣k then -(a:(ℤ_[p])) else 0
  have hb : HasLD (cycloUnit a ha) b := by
    change theta (1-X^a)=b*(1-X^a)
    ext k
    rw [coeff_theta,map_sub,mul_sub b,mul_one,map_sub,coeff_mul_X_pow']
    simp only [b,coeff_mk,coeff_one,coeff_X_pow]
    by_cases h : a≤k
    · rw [if_pos h]
      have hk : 0<k := by omega
      have div : a∣k-a ↔ a∣k := Nat.dvd_sub_iff_left h dvd_rfl
      by_cases he : k=a
      · subst k; simp [ha,ha.ne']
      · have hk' : 0<k-a := by omega
        simp [hk, hk.ne', hk',he, div]
    · have hka : k≠a := by omega
      by_cases hk : k=0
      · simp [hk,ha.ne']
      · have hn : ¬a∣k := fun h' => h (Nat.le_of_dvd (by omega) h')
        simp [hk,hn,h,hka]
  apply datum_of_coeff hb
  intro M hm
  have hd : a∣p*M ↔ a∣M := hcop.dvd_mul_left
  simp [b,Nat.mul_pos (Fact.out : p.Prime).pos hm,hm,hd]

end
end A372214.Framing

-- FrameCoordinate

namespace A372214.Framing
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

def substitution (t : (PowerSeries R)) (ht : constantCoeff t=0) : (PowerSeries R) →+* (PowerSeries R) :=
  (substAlgHom (R:=R) (HasSubst.of_constantCoeff_zero' ht)).toRingHom

lemma sub_apply (t : (PowerSeries R)) (ht : constantCoeff t=0) (A : (PowerSeries R)) :
    substitution t ht A=subst t A := by
  dsimp only [substitution,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
  exact congrFun (coe_substAlgHom _) _

@[simp] lemma sub_X (t : (PowerSeries R)) (ht : constantCoeff t=0) : substitution t ht X=t := by
  rw [sub_apply,subst_X (HasSubst.of_constantCoeff_zero' ht)]

def param (U : (PowerSeries R)ˣ) := X*(↑U⁻¹:(PowerSeries R))
@[simp] lemma param_zero (U : (PowerSeries R)ˣ) : constantCoeff (param U)=0 := by simp [param,constantCoeff_X]
lemma param_linear (U : (PowerSeries R)ˣ) : IsUnit (coeff 1 (param U)) := by
  simpa [param,coeff_one_mul] using U⁻¹.isUnit.map constantCoeff

def inverseParam (U : (PowerSeries R)ˣ) := (param U).substInvOfIsUnit (param_linear U)
@[simp] lemma inverse_zero (U : (PowerSeries R)ˣ) : constantCoeff (inverseParam U)=0 := constantCoeff_substInvOfIsUnit ..

def into (U : (PowerSeries R)ˣ) := substitution (param U) (param_zero U)
def out (U : (PowerSeries R)ˣ) := substitution (inverseParam U) (inverse_zero U)

@[simp] lemma into_out (U : (PowerSeries R)ˣ) (F : (PowerSeries R)) : into U (out U F)=F := by
  simp only [into,out,sub_apply]
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' (inverse_zero U))
    (HasSubst.of_constantCoeff_zero' (param_zero U)),inverseParam,
    subst_substInvOfIsUnit_left _ (param_zero U) _,X_subst]

@[simp] lemma out_into (U : (PowerSeries R)ˣ) (F : (PowerSeries R)) : out U (into U F)=F := by
  simp only [into,out,sub_apply]
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' (param_zero U))
    (HasSubst.of_constantCoeff_zero' (inverse_zero U)),inverseParam,
    subst_substInvOfIsUnit_right _ (param_zero U) _,X_subst]

@[simp] lemma into_X (U : (PowerSeries R)ˣ) : into U X=param U := sub_X ..
@[simp] lemma out_X (U : (PowerSeries R)ˣ) : out U X=inverseParam U := sub_X ..

def framed (U : (PowerSeries R)ˣ) := Units.map (out U).toMonoidHom U
@[simp] lemma val_framed (U : (PowerSeries R)ˣ) : (framed U:(PowerSeries R))=out U (U:(PowerSeries R)) := rfl

lemma into_inj (U : (PowerSeries R)ˣ) : Function.Injective (into U) :=
  fun _ _ h => by simpa using congrArg (out U) h

lemma param_mul (U : (PowerSeries R)ˣ) : param U*(U:(PowerSeries R))=X := by simp [param,mul_assoc]

lemma framed_cc (U : (PowerSeries R)ˣ) : constantCoeff (framed U:(PowerSeries R))=constantCoeff (U:(PowerSeries R)) := by
  rw [val_framed,out,sub_apply,cc_subst_eq (inverse_zero U)]

variable {p : ℕ} [Fact p.Prime]
lemma bounded_framed {U : (PowerSeries ℤ_[p])ˣ} (hp : 5≤p) (h : Bounded U)
    (hc : constantCoeff (U:PowerSeries ℤ_[p])=1) : Bounded (framed U) := by
  apply frame hp h hc (param U) (param_zero U) (param_mul U)
  rw [←sub_apply _ (param_zero U)]
  exact into_out U _

lemma bounded_unframe {U : (PowerSeries ℤ_[p])ˣ} (hp : 5≤p) (h : Bounded (framed U))
    (hc : constantCoeff (U:PowerSeries ℤ_[p])=1) : Bounded U := by
  have hi := bounded_inverse h
  have hc' : constantCoeff (↑((framed U)⁻¹):PowerSeries ℤ_[p])=1 := by
    have eq := congrArg constantCoeff (framed U).mul_inv
    simpa only [map_mul,framed_cc,hc,one_mul,map_one] using eq
  have ht : inverseParam U * (↑((framed U)⁻¹):PowerSeries ℤ_[p])=X := by
    have h := out_into U X
    rw [into_X,param,map_mul,out_X] at h
    exact h
  have hsub : subst (inverseParam U) (↑(U⁻¹):PowerSeries ℤ_[p])=(↑((framed U)⁻¹):PowerSeries ℤ_[p]) := by
    rw [←sub_apply _ (inverse_zero U)]
    exact congrArg Units.val (map_inv (Units.map (out U).toMonoidHom) U)
  simpa only [inv_inv] using bounded_inverse (frame hp hi hc' _ (inverse_zero U) ht hsub)

end
end A372214.Framing

-- BoundedBranch

namespace A372214.Framing
open PowerSeries A372214.Cyclotomic
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def e1 : (PowerSeries (ℤ_[p]))ˣ := cycloUnit 1 (by decide)
def plus : (PowerSeries (ℤ_[p]))ˣ := (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff (1+(X:(PowerSeries (ℤ_[p]))))) by simp)).unit
def phi : (PowerSeries (ℤ_[p]))ˣ := cycloUnit 3 (by decide) * ((e1:(PowerSeries (ℤ_[p]))ˣ)⁻¹)^2

lemma e1val : ((e1:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))=1-X := by change 1-X^1=_; rw [pow_one]
lemma plus_val : ((plus:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))=1+X := rfl

lemma phi_product : ((phi:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))*(1-X)=1+X+X^2 := by
  have h : (phi:(PowerSeries (ℤ_[p]))ˣ)*e1^2=cycloUnit 3 (by decide) := by simp [phi,mul_assoc]
  have eq := congrArg Units.val h
  change ((phi:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))*(((e1:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^2)=1-X^3 at eq
  rw [e1val] at eq
  apply (show IsUnit (1-(X:(PowerSeries (ℤ_[p])))) by rw [←e1val]; exact Units.isUnit _).mul_right_cancel
  linear_combination eq

lemma phi_zero : constantCoeff ((phi:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))=1 := by
  have h := congrArg constantCoeff (phi_product (p:=p))
  simpa using h

lemma bounded_phi (hp : 5≤p) : Bounded (phi:(PowerSeries (ℤ_[p]))ˣ) := by
  have hb : Bounded (e1:(PowerSeries (ℤ_[p]))ˣ) := bounded_cyclo 1 (by decide) (by simp)
  have h3 := bounded_cyclo (p:=p) 3 (by decide) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (by intro h; have := Nat.le_of_dvd (by decide : 0<3) h; omega)).symm
  simpa [phi,pow_two] using bounded_mul h3 (bounded_mul (bounded_inverse hb) (bounded_inverse hb))

lemma bounded_plus (hp : 5≤p) : Bounded (plus:(PowerSeries (ℤ_[p]))ˣ) := by
  have h2 := bounded_cyclo (p:=p) 2 (by decide) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (by intro h; have := Nat.le_of_dvd (by decide : 0<2) h; omega)).symm
  have eq : (plus:(PowerSeries (ℤ_[p]))ˣ) = cycloUnit 2 (by decide)*e1⁻¹ := by
    apply mul_right_cancel (b:=e1)
    rw [mul_assoc,inv_mul_cancel,mul_one]
    apply Units.ext
    change (1+X)*((e1:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))=1-X^2
    rw [e1val]; ring
  rw [eq]
  exact bounded_mul h2 (bounded_inverse (bounded_cyclo 1 (by decide) (by simp)))

def W (hp : 5≤p) : (PowerSeries (ℤ_[p]))ˣ :=
  (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff (Symmetric.w
      (R:=(ℤ_[p])) (by exact_mod_cast padic_unit_of_lt (p:=p) (k:=2) (by decide) (by omega))
      (by exact_mod_cast padic_unit_of_lt (p:=p) (k:=3) (by decide) (by omega)))) by
    rw [Symmetric.cc_w]; exact isUnit_one)).unit

lemma ccW (hp : 5≤p) : constantCoeff (W hp:(PowerSeries (ℤ_[p])))=1 := Symmetric.cc_w _ _
lemma sqW (hp : 5≤p) : (W hp:(PowerSeries (ℤ_[p])))^2=branchZ hp := rfl

theorem identify (hp : 5≤p) : (framed (W hp))^2=plus*framed (phi:(PowerSeries (ℤ_[p]))ˣ) := by
  let W := W (p:=p) hp
  let x := param W
  let Z : (PowerSeries (ℤ_[p])) := W.val^2
  let B := Units.map (into W).toMonoidHom (plus:(PowerSeries (ℤ_[p]))ˣ)
  have hB : (B:(PowerSeries (ℤ_[p])))=1+x := by change into W ((plus:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))=_; rw [plus_val,map_add,map_one,into_X]
  let F : (PowerSeries (ℤ_[p])) := Z*↑B⁻¹
  have hF : F*(1+x)=Z := by rw [←hB]; simp [F,mul_assoc]
  let y := x*F
  have hc : constantCoeff y=0 := by simp [y,x]
  let g := substitution y hc
  have gX : g X=y := sub_X .. 
  have hx : x*(Z^2+Z+1)=Z-1 := by
    apply W.isUnit.mul_right_cancel
    have hW := param_mul W
    have branch : X*(Z^2+Z+1)=(Z-1)*(W:(PowerSeries (ℤ_[p]))) := Symmetric.branch _ _
    calc
      _ = (param W*(W:(PowerSeries (ℤ_[p]))))*(Z^2+Z+1) := by dsimp [x]; ring
      _ = _ := by rw [hW,branch]
  have poly : F*(1-y)=1+y+y^2 := by
    apply (show IsUnit (1+x) from hB ▸ B.isUnit).mul_right_cancel
    rw [←hF] at hx
    dsimp [y]
    linear_combination -hx
  have hy : g ((phi:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))=F := by
    have h := congrArg g (phi_product (p:=p))
    simp only [map_mul,map_sub,map_add,map_pow,map_one,gX] at h
    have unit : IsUnit (1-y) := isUnit_iff_constantCoeff.mpr (by simp [hc])
    exact unit.mul_right_cancel (h.trans poly.symm)
  have hyx : g (param (phi:(PowerSeries (ℤ_[p]))ˣ))=x := by
    apply (phi.isUnit.map g).mul_right_cancel
    rw [←map_mul,param_mul,gX,hy]
  have hcomp (A : (PowerSeries (ℤ_[p]))) : g (into (phi:(PowerSeries (ℤ_[p]))ˣ) A)=into W A := by
    change substitution y hc (substitution _ _ A) = substitution _ _ A
    simp only [sub_apply]
    rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' (param_zero _)) (HasSubst.of_constantCoeff_zero' hc)]
    rw [←sub_apply _ hc,hyx]
  apply Units.ext
  apply into_inj W
  change into W ((framed W:(PowerSeries (ℤ_[p])))^2) = into W (((plus:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))*(framed (phi:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p]))))
  rw [map_pow,val_framed,into_out,map_mul,←hcomp (framed (phi:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p]))), val_framed,into_out,hy]
  change Z=(B:(PowerSeries (ℤ_[p])))*F
  rw [hB,mul_comm,hF]

theorem bounded_branch (hp : 5≤p) :
    ∃ b A : (PowerSeries (ℤ_[p])), theta (branchZ hp)=b*branchZ hp ∧
      theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b := by
  have hh := bounded_mul (bounded_plus hp) (bounded_framed hp (bounded_phi hp) phi_zero)
  rw [←identify hp] at hh
  have hw := bounded_unframe hp (bounded_sqrt hp hh) (ccW hp)
  have hz := bounded_mul hw hw
  simpa only [Bounded,HasLD,Units.val_mul,←sq,Units.val_pow_eq_pow_val,sqW] using hz

end
end A372214.Framing

