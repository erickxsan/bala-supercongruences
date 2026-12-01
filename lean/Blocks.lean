import Mathlib
noncomputable section
section

namespace A363990LocalVariation
/-- An index interior to a p^t-block can absorb at most t-1 powers of p. -/
theorem cancel_from_interior {p r t i : ℕ} {z : ℤ} (hp : p.Prime) (hi : i ≠ 0)
    (htr : t ≤ r) (hnot : ¬ p^t ∣ i) (h : (p : ℤ)^r ∣ (i : ℤ)*z) :
    (p : ℤ)^(r-t+1) ∣ z := by
  by_cases hz : z = 0
  · simp [hz]
  have hz' : z.natAbs ≠ 0 := by simpa using hz
  have hnat : p^r ∣ i * z.natAbs := by
    rw [← Int.natAbs_natCast i, ← Int.natAbs_mul, ← Int.natCast_dvd, Nat.cast_pow]
    exact h
  have hs := (hp.pow_dvd_iff_le_factorization (mul_ne_zero hi hz')).mp hnat
  rw [Nat.factorization_mul hi hz', Finsupp.add_apply] at hs
  have hit : i.factorization p < t :=
    lt_of_not_ge (fun he => hnot ((hp.pow_dvd_iff_le_factorization hi).mpr he))
  rw [← Nat.cast_pow, Int.natCast_dvd]
  exact (hp.pow_dvd_iff_le_factorization hz').mpr (by omega)

theorem interior_not_dvd {m L i : ℕ} (_hm : 0 < m)
    (hl : L*m < i) (hu : i < (L+1)*m) : ¬m ∣ i := by
  rintro ⟨k, rfl⟩
  rw [Nat.mul_comm m k] at hl hu
  have hkl := Nat.lt_of_mul_lt_mul_right hl
  have hku := Nat.lt_of_mul_lt_mul_right hu
  omega

theorem block_constant {m modulus L i j : ℕ} (f : ℕ → ℤ)
    (hi0 : L*m < i) (hi1 : i < (L+1)*m) (hj0 : L*m < j) (hj1 : j < (L+1)*m)
    (hstep : ∀ x, L*m < x → x < (L+1)*m → f x ≡ f (x+1) [ZMOD (modulus : ℤ)]) :
    f i ≡ f j [ZMOD (modulus : ℤ)] := by
  have forward (u v : ℕ) (hu : L*m < u) (hv : v < (L+1)*m) (huv : u ≤ v) :
      f u ≡ f v [ZMOD (modulus : ℤ)] := by
    induction v, huv using Nat.le_induction with
    | base => exact Int.ModEq.refl _
    | succ n hn ih =>
      exact (ih (by omega)).trans (hstep n (by omega) (by omega))
  by_cases h : i ≤ j
  · exact forward i j hi0 hj1 h
  · exact (forward j i hj0 hi1 (by omega)).symm

theorem block_constant_of_scaled_step {p r t L i j : ℕ} (hp : p.Prime) (htr : t ≤ r)
    (f : ℕ → ℤ) {a : ℤ} (ha : (p : ℤ)^r ∣ a)
    (hstep : ∀ x : ℕ, 0 < x → (x : ℤ)*(f (x+1)-f x) = a*f x)
    (hi0 : L*p^t < i) (hi1 : i < (L+1)*p^t)
    (hj0 : L*p^t < j) (hj1 : j < (L+1)*p^t) :
    f i ≡ f j [ZMOD (p : ℤ)^(r-t+1)] := by
  rw [← Nat.cast_pow]
  apply block_constant f hi0 hi1 hj0 hj1
  intro x hx0 hx1
  have hx : 0 < x := (Nat.zero_le _).trans_lt hx0
  have hnot := interior_not_dvd (pow_pos hp.pos t) hx0 hx1
  have h : (p : ℤ)^r ∣ (x : ℤ)*(f (x+1)-f x) := by
    rw [hstep x hx]
    exact dvd_mul_of_dvd_left ha (f x)
  rw [Int.modEq_iff_dvd, Nat.cast_pow]
  exact cancel_from_interior hp hx.ne' htr hnot h

/-- Reflection of an open interval whose endpoints are consecutive multiples of m. -/
theorem reflect_block {m L h i j : ℕ}
    (hdvd : m ∣ h) (hi : i < h) (hj : j < h)
    (hi0 : L*m < i) (hi1 : i < (L+1)*m)
    (hj0 : L*m < j) (hj1 : j < (L+1)*m) :
    ∃ L', L'*m < h-i ∧ h-i < (L'+1)*m ∧
      L'*m < h-j ∧ h-j < (L'+1)*m := by
  obtain ⟨Q, hQ⟩ := hdvd
  have hL : L < Q := Nat.lt_of_mul_lt_mul_right
    (by rw [← Nat.mul_comm m Q, ← hQ]; exact hi0.trans hi)
  let L' := Q-(L+1)
  have h1 : L'+(L+1)=Q := Nat.sub_add_cancel hL
  have h2 : (L'+1)+L=Q := by omega
  have he1 : L'*m+(L+1)*m=h := by
    rw [← Nat.add_mul,h1,Nat.mul_comm,← hQ]
  have he2 : (L'+1)*m+L*m=h := by
    rw [← Nat.add_mul,h2,Nat.mul_comm,← hQ]
  exact ⟨L', by omega, by omega, by omega, by omega⟩
end A363990LocalVariation

end
section

namespace A363990Cancellation
open Finset

theorem map_inverse_unit {m n : ℕ} (f : ZMod m →+* ZMod n) (x : ZMod m)
    (hx : IsUnit x) : f x⁻¹=(f x)⁻¹ := by
  have hunit : IsUnit (f x) := hx.map f
  calc
    f x⁻¹ = 1*f x⁻¹ := (one_mul _).symm
    _ = ((f x)⁻¹*f x)*f x⁻¹ := by rw [ZMod.inv_mul_of_unit _ hunit]
    _ = (f x)⁻¹*(f x*f x⁻¹) := by rw [mul_assoc]
    _ = (f x)⁻¹ := by rw [← map_mul,ZMod.mul_inv_of_unit _ hx,map_one,mul_one]

theorem pow_dvd_of_projection_zero {p s t : ℕ} (hp : p.Prime) (ht : t ≤ s)
    (x : ZMod (p^s))
    (hx : ZMod.castHom (pow_dvd_pow p ht) (ZMod (p^t)) x=0) :
    (p : ZMod (p^s))^t ∣ x := by
  let : NeZero (p^s) := ⟨pow_ne_zero s hp.ne_zero⟩
  have hv : ((x.val : ℕ) : ZMod (p^t))=0 := by
    rw [← ZMod.natCast_zmod_val x] at hx
    simpa only [map_natCast] using hx
  obtain ⟨a,ha⟩ := (ZMod.natCast_eq_zero_iff x.val (p^t)).mp hv
  refine ⟨(a : ZMod (p^s)),?_⟩
  calc
    x = (x.val : ZMod (p^s)) := (ZMod.natCast_zmod_val x).symm
    _ = (p : ZMod (p^s))^t*(a : ZMod (p^s)) := by rw [ha,Nat.cast_mul,Nat.cast_pow]

end A363990Cancellation

end

section

namespace A363990Cancellation
open Finset

/-- Decompose an arbitrary complete interval into adjacent equal blocks. -/
theorem sum_range_blocks {R : Type*} [AddCommMonoid R] (M q : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (M*q), f i = ∑ L ∈ range M, ∑ i ∈ Ico (L*q) ((L+1)*q), f i := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih, show (M+1)*q=M*q+q by ring]
    have hd : Disjoint (range (M*q)) (Ico (M*q) (M*q+q)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_range, Finset.mem_Ico] at hx hy
      omega
    have hu : range (M*q+q) = range (M*q) ∪ Ico (M*q) (M*q+q) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    rw [hu,Finset.sum_union hd]

/-- A blockwise constant weight of valuation s-t kills a kernel whose
complete p^t-block sums have valuation t. The multiplicity M is arbitrary. -/
theorem weighted_layer_zero {p s t M : ℕ} (hp : p.Prime) (ht : t ≤ s)
    (g b : ℕ → ZMod (p^s))
    (hkernel : ∀ L < M*p^(s-t), (p : ZMod (p^s))^t ∣
      ∑ i ∈ Ico (L*p^t) ((L+1)*p^t), b i)
    (hweight : ∀ L < M*p^(s-t), ∃ c : ZMod (p^s),
      (p : ZMod (p^s))^(s-t) ∣ c ∧
      ∀ i ∈ Ico (L*p^t) ((L+1)*p^t), g i*b i=c*b i) :
    ∑ i ∈ range (M*p^s), g i*b i=0 := by
  have hlen : M*p^s=(M*p^(s-t))*p^t := by
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel ht]
  rw [hlen,sum_range_blocks]
  apply Finset.sum_eq_zero
  intro L hL
  have hL' := Finset.mem_range.mp hL
  obtain ⟨c,hc,hconst⟩ := hweight L hL'
  rw [Finset.sum_congr rfl (fun i hi => hconst i hi),← Finset.mul_sum]
  obtain ⟨a,ha⟩ := hc
  obtain ⟨d,hd⟩ := hkernel L hL'
  rw [ha,hd]
  calc
    _ = (p : ZMod (p^s))^((s-t)+t)*(a*d) := by rw [pow_add]; ring
    _ = 0 := by rw [Nat.sub_add_cancel ht,← Nat.cast_pow,ZMod.natCast_self,zero_mul]

/-- Multiscale cancellation in ZMod(p^s). W_t is any hierarchy of coarse
weights. It is sufficient that each layer difference is blockwise constant
(after multiplying by the kernel), and divisible by p^(s-t). -/
theorem multiscale_zero {p s M : ℕ} (hp : p.Prime)
    (W : ℕ → ℕ → ZMod (p^s)) (b : ℕ → ZMod (p^s))
    (hkernel : ∀ t ≤ s, ∀ L < M*p^(s-t), (p : ZMod (p^s))^t ∣
      ∑ i ∈ Ico (L*p^t) ((L+1)*p^t), b i)
    (hdiff : ∀ t < s, ∀ L < M*p^(s-t), ∃ c : ZMod (p^s),
      (p : ZMod (p^s))^(s-t) ∣ c ∧
      ∀ i ∈ Ico (L*p^t) ((L+1)*p^t),
        (W t i-W (t+1) i)*b i=c*b i)
    (htop : ∀ L < M, ∃ c : ZMod (p^s),
      ∀ i ∈ Ico (L*p^s) ((L+1)*p^s), W s i*b i=c*b i) :
    ∑ i ∈ range (M*p^s), W 0 i*b i=0 := by
  have htel (m i : ℕ) :
      (∑ t ∈ range m, (W t i-W (t+1) i))=W 0 i-W m i := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih]; ring
  have hpoint (i : ℕ) : W 0 i*b i=W s i*b i+
      ∑ t ∈ range s, (W t i-W (t+1) i)*b i := by
    rw [← Finset.sum_mul,htel]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hpoint i),Finset.sum_add_distrib,Finset.sum_comm]
  have htop0 : ∑ i ∈ range (M*p^s), W s i*b i=0 := by
    apply weighted_layer_zero hp (le_refl s) (W s) b (hkernel s le_rfl)
    intro L hL
    simp only [Nat.sub_self,pow_zero,mul_one] at hL ⊢
    obtain ⟨c,hc⟩ := htop L hL
    exact ⟨c,one_dvd _,hc⟩
  have hmid : ∑ t ∈ range s, ∑ i ∈ range (M*p^s), (W t i-W (t+1) i)*b i=0 := by
    apply Finset.sum_eq_zero
    intro t ht
    exact weighted_layer_zero hp (Finset.mem_range.mp ht).le
      (fun i => W t i-W (t+1) i) b (hkernel t (Finset.mem_range.mp ht).le)
      (hdiff t (Finset.mem_range.mp ht))
  rw [htop0,hmid,add_zero]

end A363990Cancellation

end

section

namespace A363990Cancellation
open Finset

theorem block_quotient {q L i : ℕ} (hq : 0 < q) (hi : L*q ≤ i ∧ i < (L+1)*q) : i/q=L := by
  apply Nat.le_antisymm
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).mpr hi.2)
  · exact (Nat.le_div_iff_mul_le hq).mpr hi.1

theorem parent_quotient {p t L i : ℕ} (hp : 0 < p)
    (hi : L*p^t ≤ i ∧ i < (L+1)*p^t) : i/p^(t+1)=L/p := by
  rw [pow_succ,← Nat.div_div_eq_div_mul,block_quotient (pow_pos hp t) hi]

theorem cast_int_pow_dvd {p s e d : ℕ} {a : ℤ}
    (h : (p : ℤ)^e ∣ a) (hd : d ≤ e) :
    (p : ZMod (p^s))^d ∣ (a : ZMod (p^s)) := by
  have hcast : (p : ZMod (p^s))^e ∣ (a : ZMod (p^s)) := by
    obtain ⟨c,hc⟩ := h
    refine ⟨(c : ZMod (p^s)),?_⟩
    rw [hc,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  exact (pow_dvd_pow (p : ZMod (p^s)) hd).trans hcast

end A363990Cancellation

end

section

namespace A361712
open Finset

noncomputable def unitRange (p L : ℕ) : Finset ℕ := (Ico 1 L).filter (fun j => ¬p∣j)

/-- Permuting units by a single unit annihilates their power sum whenever
v^e-1 is itself a unit. -/
theorem sum_units_inv_pow_zero {R : Type*} [CommRing R] [Fintype Rˣ]
    (e : ℕ) (v : Rˣ) (hv : IsUnit ((v : R)^e-1)) :
    ∑ u : Rˣ, (((u⁻¹ : Rˣ) : R)^e)=0 := by
  classical
  have h := Equiv.sum_comp (Equiv.mulLeft v) (fun u : Rˣ => (u : R)^e)
  change (∑ u : Rˣ, ((v*u : Rˣ) : R)^e)=(∑ u : Rˣ, (u : R)^e) at h
  simp only [Units.val_mul,mul_pow,← Finset.mul_sum] at h
  have hz : (∑ u : Rˣ, (u : R)^e)=0 := by
    apply hv.mul_right_eq_zero.mp
    calc
      _ = (v : R)^e*(∑ u : Rˣ,(u : R)^e)-(∑ u : Rˣ,(u : R)^e) := by ring
      _ = 0 := sub_eq_zero.mpr h
  have hi := Equiv.sum_comp (Equiv.inv Rˣ) (fun u : Rˣ => (u : R)^e)
  change (∑ u : Rˣ, (((u⁻¹ : Rˣ) : R)^e))=(∑ u : Rˣ,(u : R)^e) at hi
  exact hi.trans hz

/-- Exact natural representatives for the units modulo a prime power. -/
theorem sum_unitRange_eq_units {p h : ℕ} [NeZero (p^h)] (hp : p.Prime) (hh : 1 ≤ h) (e : ℕ) :
    (∑ j ∈ unitRange p (p^h), ((j : ZMod (p^h))^e)⁻¹)=
      ∑ u : (ZMod (p^h))ˣ, (((u⁻¹ : (ZMod (p^h))ˣ) : ZMod (p^h))^e) := by
  classical
  let : NeZero (p^h) := ⟨pow_ne_zero h hp.ne_zero⟩
  have hbase : (∑ j ∈ unitRange p (p^h), ((j : ZMod (p^h))^e)⁻¹)=
      ∑ u : (ZMod (p^h))ˣ, ((u : ZMod (p^h))^e)⁻¹ := by
    apply Finset.sum_bij (fun j hj => ZMod.unitOfCoprime j
      (((hp.coprime_iff_not_dvd).mpr (Finset.mem_filter.mp hj).2).symm.pow_right h))
    · intro _ _; exact mem_univ _
    · intro a ha b hb hab
      have hc : (a : ZMod (p^h))=(b : ZMod (p^h)) := by
        simpa only [ZMod.coe_unitOfCoprime] using congrArg Units.val hab
      have hal : a < p^h := (mem_Ico.mp (mem_filter.mp ha).1).2
      have hbl : b < p^h := (mem_Ico.mp (mem_filter.mp hb).1).2
      have hv := congrArg ZMod.val hc
      simpa only [ZMod.val_natCast_of_lt hal,ZMod.val_natCast_of_lt hbl] using hv
    · intro u _
      have hcop : Nat.Coprime (u : ZMod (p^h)).val (p^h) := by
        rw [← ZMod.isUnit_iff_coprime]
        simpa only [ZMod.natCast_zmod_val] using u.isUnit
      have hnd : ¬p ∣ (u : ZMod (p^h)).val := by
        intro hd
        have he := Nat.dvd_gcd hd (dvd_pow_self p (by omega : h ≠ 0))
        rw [hcop.gcd_eq_one] at he
        exact hp.not_dvd_one he
      have hvpos : 1 ≤ (u : ZMod (p^h)).val := by
        have : (u : ZMod (p^h)).val ≠ 0 := by intro he; exact hnd (he ▸ dvd_zero p)
        omega
      refine ⟨(u : ZMod (p^h)).val,mem_filter.mpr
        ⟨mem_Ico.mpr ⟨hvpos,ZMod.val_lt _⟩,hnd⟩,?_⟩
      ext
      simp only [ZMod.coe_unitOfCoprime,ZMod.natCast_zmod_val]
    · intro j hj
      simp only [ZMod.coe_unitOfCoprime]
  rw [hbase]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← Units.val_pow_eq_pow_val,ZMod.inv_coe_unit,← inv_pow,Units.val_pow_eq_pow_val]

end A361712

end
section

namespace A363983
open A363990LocalVariation

lemma half_to_block {q L i:ℕ} (hi0:L*q < 2*i) (hi1:2*i < (L+1)*q) :
 (L/2)*q < i ∧ i < (L/2+1)*q := by
 have h0:2*(L/2)≤L := by omega
 have h1:L+1≤2*(L/2+1) := by omega
 constructor
 · nlinarith [Nat.mul_le_mul_right q h0]
 · nlinarith [Nat.mul_le_mul_right q h1]

lemma choose_top_step (A x:ℕ):
 ((x+1:ℕ):ℤ)*(((x+1).choose A:ℤ)-(x.choose A:ℤ))=
 (A:ℤ)*((x+1).choose A:ℤ) := by
 by_cases h:A≤x+1
 · have hc:=Nat.choose_mul_succ_eq x A
   have hh:=congrArg (fun n:ℕ=>(n:ℤ)) hc
   push_cast [Nat.cast_sub h] at hh
   push_cast
   linear_combination -hh
 · have h1:=Nat.choose_eq_zero_of_lt (by omega:x+1 < A)
   have h0:=Nat.choose_eq_zero_of_lt (by omega:x < A)
   simp [h0,h1]

lemma choose_top_variation {p r t A L i j:ℕ} (hp:p.Prime) (htr:t≤r)
 (ha:(p:ℤ)^r∣(A:ℤ))
 (hi0:L*p^t < i) (hi1:i < (L+1)*p^t)
 (hj0:L*p^t < j) (hj1:j < (L+1)*p^t):
 (p:ℤ)^(r-t+1)∣(i.choose A:ℤ)-(j.choose A:ℤ) := by
 have forward (u v:ℕ) (hu:L*p^t < u) (hv:v < (L+1)*p^t) (huv:u≤v):
   (u.choose A:ℤ) ≡ (v.choose A:ℤ) [ZMOD (p:ℤ)^(r-t+1)] := by
  induction v,huv using Nat.le_induction with
  | base => exact Int.ModEq.refl _
  | succ n hn ih =>
   have hstep:(p:ℤ)^(r-t+1)∣((n+1).choose A:ℤ)-(n.choose A:ℤ) := by
    apply cancel_from_interior hp (by omega) htr
      (interior_not_dvd (pow_pos hp.pos t) (by omega) hv)
    rw [choose_top_step]
    exact dvd_mul_of_dvd_left ha _
   exact (ih (by omega)).trans (Int.modEq_iff_dvd.mpr hstep)
 apply Int.modEq_iff_dvd.mp
 by_cases h:i≤j
 · exact (forward i j hi0 hj1 h).symm
 · exact forward j i hj0 hi1 (by omega)


end A363983
end
section

namespace A363983
open Finset A363990Cancellation

noncomputable def halfCoarse (p : ℕ) (W : ℕ → ℤ) (t x : ℕ) : ℤ :=
 if t=0 then W (x/2) else W (((x/p^t)*p^t)/2+1)

lemma anchor_interior {q L : ℕ} (hq:3≤q):
 L*q  <  2*(L*q/2+1) ∧ 2*(L*q/2+1)  <  (L+1)*q := by
 have he:(L+1)*q=L*q+q := by ring
 constructor  <;> omega

lemma halfCoarse_on_block {p t L x:ℕ} (hp:0 < p) (ht:1≤t) (W:ℕ→ℤ)
 (hx:L*p^t≤x ∧ x < (L+1)*p^t):
 halfCoarse p W t x=halfCoarse p W t (L*p^t) := by
 simp only [halfCoarse,show ¬t=0 by omega,if_false,
   block_quotient (pow_pos hp t) hx,Nat.mul_div_cancel _ (pow_pos hp t)]

lemma halfCoarse_parent_on_block {p t L x:ℕ} (hp:0 < p) (W:ℕ→ℤ)
 (hx:L*p^t≤x ∧ x < (L+1)*p^t):
 halfCoarse p W (t+1) x=halfCoarse p W (t+1) (L*p^t) := by
 have hstart:L*p^t/p^(t+1)=L/p := by
  rw [pow_succ,←Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (pow_pos hp t)]
 simp only [halfCoarse,Nat.succ_ne_zero,if_false,parent_quotient hp hx,hstart]

theorem half_weighted_zero {p r M:ℕ} (hp:p.Prime) (hp3:3≤p) (hr:1≤r)
 (W:ℕ→ℤ) (K:ℕ→ZMod (p^r))
 (hodd:∀x,¬Even x→K x=0) (hdvd:∀x,p∣x→K x=0)
 (hvar:∀t,1≤t→t≤r→∀L i j,
   L*p^t  <  2*i→2*i  <  (L+1)*p^t→L*p^t  <  2*j→2*j  <  (L+1)*p^t→
   (p:ℤ)^(r-t+1)∣W i-W j)
 (hkernel:∀t≤r,∀L  <  M*p^(r-t),(p:ZMod (p^r))^t∣
   ∑x∈Ico (L*p^t) ((L+1)*p^t),K x):
 ∑x∈range (M*p^r),(W (x/2):ZMod (p^r))*K x=0 := by
 let C:ℕ→ℕ→ZMod (p^r):=fun t x=>(halfCoarse p W t x:ZMod (p^r))
 have hdiff:∀t  <  r,∀L  <  M*p^(r-t),∃c:ZMod (p^r),
   (p:ZMod (p^r))^(r-t)∣c ∧ ∀x∈Ico (L*p^t) ((L+1)*p^t),
   (C t x-C (t+1) x)*K x=c*K x := by
  intro t ht L hL
  by_cases ht0:t=0
  · subst t
    simp only [pow_zero,mul_one,Nat.sub_zero] at hL ⊢
    by_cases hLp:p∣L
    · refine ⟨0,dvd_zero _,?_⟩
      intro x hx
      have he:x=L := by have :=mem_Ico.mp hx;omega
      subst x
      simp [hdvd L hLp]
    · by_cases hLe:Even L
      · let a:=((L/p)*p)/2+1
        have ha:=anchor_interior (L:=L/p) hp3
        have hlo:(L/p)*p  <  L := by
          have hmod:=Nat.mod_add_div L p
          rw [Nat.mul_comm p (L/p)] at hmod
          have hne:L%p≠0 := by simpa only [Nat.dvd_iff_mod_eq_zero] using hLp
          have hh:=Nat.div_mul_le_self L p
          omega
        have hhi:L  <  (L/p+1)*p := (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self _)
        have hEven:2*(L/2)=L := by obtain ⟨k,hk⟩:=hLe;omega
        have hv:=hvar 1 (by omega) hr (L/p) (L/2) a
          (by simpa only [pow_one,hEven] using hlo)
          (by simpa only [pow_one,hEven] using hhi)
          (by simpa only [pow_one,a] using ha.1)
          (by simpa only [pow_one,a] using ha.2)
        have hv':(p:ℤ)^r∣W (L/2)-W a := by simpa only [show r-1+1=r by omega] using hv
        refine ⟨((W (L/2)-W a:ℤ):ZMod (p^r)),cast_int_pow_dvd hv' le_rfl,?_⟩
        intro x hx
        have he:x=L := by have :=mem_Ico.mp hx;omega
        subst x
        dsimp [C,halfCoarse,a]
        simp only [pow_one,Int.cast_sub]
      · refine ⟨0,dvd_zero _,?_⟩
        intro x hx
        have he:x=L := by have :=mem_Ico.mp hx;omega
        subst x
        simp [hodd L hLe]
  · let a:=L*p^t/2+1
    let b:=(L/p)*p^(t+1)/2+1
    have ht1:1≤t := by omega
    have hq:3≤p^t := by
      calc 3≤p:=hp3
           _≤p^t:=le_self_pow₀ (by omega:1≤p) (by omega:t≠0)
    have hqp:3≤p^(t+1) := by
      calc 3≤p:=hp3
           _≤p^(t+1):=le_self_pow₀ (by omega:1≤p) (by omega:t+1≠0)
    have ha:=anchor_interior (L:=L) hq
    have hb:=anchor_interior (L:=L/p) hqp
    have hparent0:(L/p)*p^(t+1)≤L*p^t := by
      calc _=(L/p*p)*p^t:=by rw [pow_succ];ring
           _≤L*p^t:=Nat.mul_le_mul_right _ (Nat.div_mul_le_self L p)
    have hparent1:(L+1)*p^t≤(L/p+1)*p^(t+1) := by
      calc _≤((L/p+1)*p)*p^t:=Nat.mul_le_mul_right _ (by have hh : L < (L/p+1)*p := (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self (L/p));omega)
           _=(L/p+1)*p^(t+1):=by rw [pow_succ];ring
    have hv:=hvar (t+1) (by omega) (by omega) (L/p) a b
      (by dsimp [a];omega) (by dsimp [a];omega)
      (by simpa only [b] using hb.1) (by simpa only [b] using hb.2)
    have hv':(p:ℤ)^(r-t)∣W a-W b := by
      simpa only [show r-(t+1)+1=r-t by omega] using hv
    have hcs:halfCoarse p W t (L*p^t)=W a := by
      simp only [halfCoarse,ht0,if_false,Nat.mul_div_cancel _ (pow_pos hp.pos t)];rfl
    have hcp:halfCoarse p W (t+1) (L*p^t)=W b := by
      have hh:L*p^t/p^(t+1)=L/p := by rw [pow_succ,←Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (pow_pos hp.pos t)]
      simp only [halfCoarse,Nat.succ_ne_zero,if_false,hh];rfl
    refine ⟨((W a-W b:ℤ):ZMod (p^r)),cast_int_pow_dvd hv' le_rfl,?_⟩
    intro x hx
    dsimp [C]
    rw [halfCoarse_on_block hp.pos ht1 W (mem_Ico.mp hx),halfCoarse_parent_on_block hp.pos W (mem_Ico.mp hx),hcs,hcp,Int.cast_sub]
 have htop:∀L  <  M,∃c:ZMod (p^r),∀x∈Ico (L*p^r) ((L+1)*p^r),C r x*K x=c*K x := by
  intro L hL
  refine ⟨C r (L*p^r),?_⟩
  intro x hx
  dsimp [C]
  rw [halfCoarse_on_block hp.pos hr W (mem_Ico.mp hx)]
 have h:=multiscale_zero hp C K hkernel hdiff htop
 simpa [C,halfCoarse] using h
end A363983

end
section

namespace A363983Half
open Finset

def low (p q : ℕ) : Finset ℕ := (Ico 1 (q/2+1)).filter (fun j => ¬p∣j)
def high (p q : ℕ) : Finset ℕ := (Ico (q/2+1) q).filter (fun j => ¬p∣j)

def kernel (q j : ℕ) : ZMod q := ((j : ZMod q)^2)⁻¹

theorem two_coprime_pow {p t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime 2 (p^t) :=
  ((hp.coprime_iff_not_dvd.mpr (fun hd => by
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega)).symm).pow_right t

theorem complete_zero {p t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ht : 0 < t) :
    ∑ j ∈ A361712.unitRange p (p^t), kernel (p^t) j = 0 := by
  let : NeZero (p^t) := ⟨pow_ne_zero t hp.ne_zero⟩
  let v := ZMod.unitOfCoprime 2 (two_coprime_pow (t:=t) hp hp5)
  have hc3 : Nat.Coprime 3 (p^t) :=
    ((hp.coprime_iff_not_dvd.mpr (fun hd => by
      have := Nat.le_of_dvd (by decide : 0 < 3) hd
      omega)).symm).pow_right t
  have hv : IsUnit ((v : ZMod (p^t))^2-1) := by
    have he : ((v : ZMod (p^t))^2-1)=(3 : ZMod (p^t)) := by
      simp only [v,ZMod.coe_unitOfCoprime]
      ring
    rw [he]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hc3
  simp only [kernel]
  rw [A361712.sum_unitRange_eq_units hp ht]
  exact A361712.sum_units_inv_pow_zero 2 v hv

private theorem reflect_eq (q j : ℕ) (hj : j ≤ q) : kernel q (q-j) = kernel q j := by
  unfold kernel
  rw [Nat.cast_sub hj, ZMod.natCast_self, zero_sub, neg_sq]

theorem high_eq_low {p q : ℕ} (hq : q % 2 = 1) (hd : p ∣ q) :
    ∑ j ∈ high p q, kernel q j = ∑ j ∈ low p q, kernel q j := by
  classical
  symm
  apply sum_bij (fun j _ => q-j)
  · intro j hj
    rcases mem_filter.mp hj with ⟨hj,hnd⟩
    rcases mem_Ico.mp hj with ⟨hl,hr⟩
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    intro h
    have hs : q-j+j=q := Nat.sub_add_cancel (by omega)
    exact hnd ((Nat.dvd_add_right h).mp (hs.symm ▸ hd))
  · intro i hi j hj h
    have hi' := (mem_Ico.mp (mem_filter.mp hi).1).2
    have hj' := (mem_Ico.mp (mem_filter.mp hj).1).2
    omega
  · intro j hj
    rcases mem_filter.mp hj with ⟨hj,hnd⟩
    rcases mem_Ico.mp hj with ⟨hl,hr⟩
    refine ⟨q-j,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩,by omega⟩
    intro h
    have hs : q-j+j=q := Nat.sub_add_cancel (by omega)
    exact hnd ((Nat.dvd_add_right h).mp (hs.symm ▸ hd))
  · intro j hj
    exact (reflect_eq q j (by have := (mem_Ico.mp (mem_filter.mp hj).1).2; omega)).symm

theorem low_zero {p t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ht : 0 < t) :
    ∑ j ∈ low p (p^t), kernel (p^t) j = 0 := by
  let q := p^t
  have hqo : q % 2 = 1 := Nat.odd_iff.mp ((hp.odd_of_ne_two (by omega)).pow)
  have hpq : p ∣ q := dvd_pow_self p ht.ne'
  have he : low p q ∪ high p q = A361712.unitRange p q := by
    ext j
    simp only [low,high,A361712.unitRange,mem_union,mem_filter,mem_Ico]
    omega
  have hd : Disjoint (low p q) (high p q) := by
    rw [Finset.disjoint_left]
    intro j hj hk
    have h1 := (mem_Ico.mp (mem_filter.mp hj).1).2
    have h2 := (mem_Ico.mp (mem_filter.mp hk).1).1
    omega
  have hn := complete_zero hp hp5 ht
  change ∑j ∈ A361712.unitRange p q, kernel q j = 0 at hn
  rw [← he,sum_union hd,high_eq_low hqo hpq,← two_mul] at hn
  have hu : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr
    (two_coprime_pow (t:=t) hp hp5)
  exact hu.mul_right_eq_zero.mp hn

private theorem double_div_shift (q B j : ℕ) (hq : 0 < q) :
    2*(q*B+j)/q = 2*B+(2*j)/q := by
  rw [show 2*(q*B+j)=q*(2*B)+2*j by ring, Nat.mul_add_div hq]

private theorem mod_dvd_shift {p q B j : ℕ} (h : p ∣ q) :
    (p ∣ q*B+j) ↔ p ∣ j :=
  Nat.dvd_add_right (dvd_mul_of_dvd_left h B)

private theorem kernel_shift (q B j : ℕ) : kernel q (q*B+j) = kernel q j := by
  simp [kernel,Nat.cast_add,Nat.cast_mul]

/-- An entire half block of residue classes, selected by the doubled position. -/
def residueHalf (p q e : ℕ) : Finset ℕ := if e = 0 then low p q else high p q

private theorem mem_residueHalf {p q e j : ℕ} (hq : 0 < q) (hqo : q % 2 = 1)
    (he : e < 2) :
    j ∈ residueHalf p q e ↔ j < q ∧ ¬p∣j ∧ (2*j)/q=e := by
  by_cases hz : e = 0
  · subst e
    rw [residueHalf, if_pos rfl, low, mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1,h2⟩,hd⟩
      have hd0 := Nat.div_eq_of_lt (show 2*j < q by omega)
      exact ⟨by omega,hd,hd0⟩
    · rintro ⟨hqj,hd,he⟩
      have hlt := Nat.lt_mul_div_succ (2*j) hq
      rw [he] at hlt
      have hn : j ≠ 0 := fun h => hd (h ▸ dvd_zero p)
      exact ⟨⟨by omega,by omega⟩,hd⟩
  · have h1 : e=1 := by omega
    subst e
    simp only [residueHalf, if_neg Nat.one_ne_zero, high, mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1,h2⟩,hd⟩
      have he := Nat.div_eq_of_lt_le (k:=1) (n:=q) (m:=2*j)
        (by omega) (by omega)
      exact ⟨h2,hd,he⟩
    · rintro ⟨hqj,hd,he⟩
      have hl := Nat.div_mul_le_self (2*j) q
      rw [he, one_mul] at hl
      exact ⟨⟨by omega,hqj⟩,hd⟩

/-- Every complete doubled-index half block has inverse-square sum zero. -/
theorem half_kernel_zero {p t b L : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ht : 0 < t)
    (hbound : (b+1)*p^t ≤ 2*L) :
    ∑ j ∈ (range L).filter (fun j => 2*j/p^t=b ∧ ¬p∣j), kernel (p^t) j = 0 := by
  classical
  let q := p^t
  have hq : 0 < q := pow_pos hp.pos _
  have hqo : q % 2 = 1 := Nat.odd_iff.mp ((hp.odd_of_ne_two (by omega)).pow)
  have hpq : p ∣ q := dvd_pow_self p ht.ne'
  let B := b/2
  let e := b%2
  have he : e < 2 := Nat.mod_lt _ (by decide)
  have hb : 2*B+e=b := Nat.div_add_mod b 2
  let S := (range L).filter (fun j => 2*j/q=b ∧ ¬p∣j)
  change ∑ j ∈ S, kernel q j = 0
  have hs : (∑ j ∈ residueHalf p q e, kernel q j) = ∑ j ∈ S, kernel q j := by
    apply sum_bij (fun j _ => q*B+j)
    · intro j hj
      obtain ⟨hjq,hnd,hd⟩ := (mem_residueHalf hq hqo he).mp hj
      have h := double_div_shift q B j hq
      rw [hd,hb] at h
      have hlt := Nat.lt_mul_div_succ (2*(q*B+j)) hq
      rw [h, Nat.mul_comm q (b+1)] at hlt
      exact mem_filter.mpr ⟨mem_range.mpr (by change (b+1)*q ≤ 2*L at hbound; omega),
        h, fun hh => hnd ((mod_dvd_shift (B:=B) hpq).mp hh)⟩
    · intro i hi j hj h
      omega
    · intro j hj
      obtain ⟨_,hd,hnd⟩ := mem_filter.mp hj
      let r := j%q
      have hrq : r < q := Nat.mod_lt _ hq
      have hsep : q*(j/q)+r=j := Nat.div_add_mod j q
      have h := double_div_shift q (j/q) r hq
      rw [hsep,hd] at h
      have hsmall : 2*r/q < 2 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
      have hsame : 2*(j/q)+(2*r)/q = 2*B+e := h.symm.trans hb.symm
      have hB : j/q=B := by
        have hh := congrArg (fun a : ℕ => a/2) hsame
        simpa only [Nat.mul_add_div (by decide : 0 < 2),
          Nat.div_eq_of_lt hsmall, Nat.div_eq_of_lt he, add_zero] using hh
      have her : 2*r/q=e := by
        rw [hB] at hsame
        exact Nat.add_left_cancel hsame
      rw [hB] at hsep
      refine ⟨r,(mem_residueHalf hq hqo he).mpr ⟨hrq,?_,her⟩,hsep⟩
      exact fun hh => hnd (hsep ▸ (mod_dvd_shift (B:=B) hpq).mpr hh)
    · intro j hj
      exact (kernel_shift q B j).symm
  rw [← hs]
  by_cases he0 : e = 0
  · rw [residueHalf,if_pos he0]
    exact low_zero hp hp5 ht
  · rw [residueHalf,if_neg he0,high_eq_low hqo hpq]
    exact low_zero hp hp5 ht

end A363983Half

end

section

namespace A363983Half
open Finset

noncomputable def doubledKernel (p r x : ℕ) : ZMod (p^r) :=
  if x % 2 = 0 ∧ ¬ p ∣ x / 2 then kernel (p^r) (x/2) else 0

theorem doubledKernel_odd (p r x : ℕ) (hx : ¬ Even x) : doubledKernel p r x = 0 := by
  apply if_neg
  intro h
  apply hx
  refine ⟨x/2, ?_⟩
  have hh := Nat.div_add_mod x 2
  rw [h.1, add_zero] at hh
  omega

theorem doubledKernel_dvd (p r x : ℕ) (hx : p ∣ x) (hp : p.Prime)
    (hp5 : 5 ≤ p) : doubledKernel p r x = 0 := by
  apply if_neg
  intro h
  have hh := Nat.div_add_mod x 2
  rw [h.1, add_zero] at hh
  have h2 : ¬ p ∣ 2 := fun hz => by have := Nat.le_of_dvd (by decide : 0 < 2) hz; omega
  apply h.2
  exact ((hp.dvd_mul.mp (hh.symm ▸ hx)).resolve_left h2)

private theorem doubledKernel_map {p r t x : ℕ} (hp : p.Prime) (hr : 0 < r) (ht : t ≤ r) :
    ZMod.castHom (pow_dvd_pow p ht) (ZMod (p^t)) (doubledKernel p r x) =
      doubledKernel p t x := by
  by_cases hx : x%2=0 ∧ ¬p∣x/2
  · simp only [doubledKernel, if_pos hx, kernel]
    have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr hx.2
    rw [A363990Cancellation.map_inverse_unit _ _ (hu.pow 2), map_pow, map_natCast]
  · simp [doubledKernel, hx]

private theorem doubledKernel_at_modulus {p t b L : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ht : 0 < t) (hb : (b+1)*p^t ≤ 2*L) :
    ∑ x ∈ Ico (b*p^t) ((b+1)*p^t), doubledKernel p t x = 0 := by
  classical
  let S := (Ico (b*p^t) ((b+1)*p^t)).filter (fun x => x%2=0 ∧ ¬p∣x/2)
  have hs : (∑ x ∈ S, kernel (p^t) (x/2)) =
      ∑ j ∈ (range L).filter (fun j => 2*j/p^t=b ∧ ¬p∣j), kernel (p^t) j := by
    apply sum_bij (fun x _ => x/2)
    · intro x hx
      obtain ⟨hxI,hx2,hxp⟩ := mem_filter.mp hx
      obtain ⟨hxlo,hxhi⟩ := mem_Ico.mp hxI
      have he : 2*(x/2)=x := by
        simpa only [hx2, add_zero] using Nat.div_add_mod x 2
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, hxp⟩
      rw [he]
      exact Nat.div_eq_of_lt_le hxlo hxhi
    · intro x hx y hy h
      have hxe := (mem_filter.mp hx).2.1
      have hye := (mem_filter.mp hy).2.1
      omega
    · intro j hj
      obtain ⟨_,hjdiv,hjp⟩ := mem_filter.mp hj
      have hq := pow_pos hp.pos t
      have hjlo := Nat.div_mul_le_self (2*j) (p^t)
      have hjhi := Nat.lt_mul_div_succ (2*j) hq
      rw [hjdiv] at hjlo hjhi
      rw [Nat.mul_comm (p^t) (b+1)] at hjhi
      have he : 2*j/2=j := by omega
      refine ⟨2*j, mem_filter.mpr ⟨mem_Ico.mpr ⟨hjlo,hjhi⟩, ?_, ?_⟩, he⟩
      · omega
      · simpa only [he] using hjp
    · intro x hx
      rfl
  rw [← half_kernel_zero hp hp5 ht hb, ← hs]
  change _ = ∑ x ∈ S, kernel (p^t) (x/2)
  rw [show S = _ from rfl, sum_filter]
  rfl

theorem doubledKernel_block_dvd {p r t b L : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ht : t ≤ r) (hb : (b+1)*p^t ≤ 2*L) :
    (p : ZMod (p^r))^t ∣ ∑ x ∈ Ico (b*p^t) ((b+1)*p^t), doubledKernel p r x := by
  by_cases ht0 : t=0
  · simp [ht0]
  apply A363990Cancellation.pow_dvd_of_projection_zero hp ht
  rw [map_sum]
  rw [sum_congr rfl (fun x _ => doubledKernel_map hp (by omega) ht)]
  exact doubledKernel_at_modulus hp hp5 (by omega) hb

end A363983Half

end
section

namespace A363983
open Finset A363983Half

lemma sum_even_double {R:Type*} [AddCommMonoid R] (L:ℕ) (f:ℕ→R):
 (∑x∈range (2*L),if Even x then f (x/2) else 0)=∑k∈range L,f k := by
 rw [←sum_filter]
 symm
 apply sum_nbij' (fun k=>2*k) (fun x=>x/2)
 · intro k hk
   simp only [mem_filter,mem_range] at *
   exact ⟨by omega,⟨k,by omega⟩⟩
 · intro x hx
   simp only [mem_filter,mem_range] at hx ⊢
   obtain ⟨k,hk⟩:=hx.2
   omega
 · intro k hk
   omega
 · intro x hx
   obtain ⟨k,hk⟩:=(mem_filter.mp hx).2
   omega
 · intro k hk
   congr 1
   omega

noncomputable def inverseLift (p r k:ℕ):ℤ := ((k:ZMod (p^r))⁻¹).val

lemma inverseLift_cast {p r k:ℕ} (hp:p.Prime): (inverseLift p r k:ZMod (p^r))=(k:ZMod (p^r))⁻¹ := by
 haveI : NeZero (p^r) := ⟨pow_ne_zero _ hp.ne_zero⟩
 simp only [inverseLift,Int.cast_natCast,ZMod.natCast_zmod_val]

lemma index_unit {p r k:ℕ} (hp:p.Prime) (hk:¬p∣k):IsUnit (k:ZMod (p^r)) :=
 (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr hk).symm.pow_right r)

lemma inverseLift_spec {p r k:ℕ} (hp:p.Prime) (hk:¬p∣k):
 (p:ℤ)^r∣(k:ℤ)*inverseLift p r k-1 := by
 rw [←Nat.cast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd]
 push_cast
 rw [inverseLift_cast hp,ZMod.mul_inv_of_unit _ (index_unit hp hk),sub_self]

lemma kernel_eq_inverseLift {p r k:ℕ} (hp:p.Prime) (hk:¬p∣k):
 kernel (p^r) k=(inverseLift p r k:ZMod (p^r))^2 := by
 rw [inverseLift_cast hp]
 have hu:=index_unit (r:=r) hp hk
 apply (hu.pow 2).mul_left_cancel
 rw [kernel,ZMod.mul_inv_of_unit _ (hu.pow 2)]
 rw [show (k:ZMod (p^r))^2*((k:ZMod (p^r))⁻¹)^2=
   ((k:ZMod (p^r))*(k:ZMod (p^r))⁻¹)^2 by ring,
   ZMod.mul_inv_of_unit _ hu]
 norm_num

lemma doubled_sum_eq (W : ℕ → ℤ) (p r N:ℕ):
 (∑x∈range (2*N),(W (x/2):ZMod (p^r))*doubledKernel p r x)=
 ∑k∈(range N).filter (fun k=>¬p∣k),(W k:ZMod (p^r))*kernel (p^r) k := by
 rw [sum_filter]
 have he:(∑x∈range (2*N),(W (x/2):ZMod (p^r))*doubledKernel p r x)=
   ∑x∈range (2*N),if Even x then
     (if ¬p∣x/2 then (W (x/2):ZMod (p^r))*kernel (p^r) (x/2) else 0) else 0 := by
  apply sum_congr rfl
  intro x hx
  by_cases hxe:Even x
  · have hxm:x%2=0 := by obtain ⟨k,hk⟩:=hxe;omega
    by_cases hxp:p∣x/2 <;> simp [doubledKernel,hxm,hxp,hxe]
  · simp [doubledKernel_odd p r x hxe,hxe]
 rw [he]
 exact sum_even_double N (fun k=>if ¬p∣k then (W k:ZMod (p^r))*kernel (p^r) k else 0)


end A363983
end
end
