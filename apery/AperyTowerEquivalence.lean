import AperyTowerSign

namespace AperyTowerPair
open Finset PowerSeries AperyDiagonal AperyExpTransport AperyTowerTransport AperyTowerPure
open OeisA363986Part23
open scoped PowerSeries

variable {p : ℕ} [Fact p.Prime]

private noncomputable abbrev Q (p : ℕ) [Fact p.Prime] (s : Bool) := obstruction p (Fact.out : p.Prime).ne_zero s

theorem coefficient_sign_iff (hp : 7≤p) {a M : ℕ} (hm : p^a∣M) :
    pDvdRat p (a+3) (coeff M (Q p true)) ↔ pDvdRat p (a+3) (coeff M (Q p false)) := by
  have h := obstruction_sign hp hm
  constructor <;> intro v <;> simpa only [add_sub_cancel_left,add_sub_cancel_right] using pDvdRat_sub h v

/-- At the first unresolved height the two tests at p³ agree unconditionally. -/
theorem height_three_sign_iff (hp : 7≤p) :
    ((p:ℤ)^9 ∣ (u true (p^3)).num-(u true (p^2)).num) ↔
    ((p:ℤ)^9 ∣ (u false (p^3)).num-(u false (p^2)).num) := by
  have sub (s : Bool) : pDvdRat p 5 (coeff (p^2) (Q p s)-coeff (p^2) (obstruction2 p s)) := by
    simpa only [map_sub] using pDvdRat_mono (by decide : 5≤6) (obstruction_difference hp s (p^2))
  have eqn (s : Bool) : pDvdRat p 5 (coeff (p^2) (obstruction2 p s)) ↔
      pDvdRat p 5 (coeff (p^2) (Q p s)) := by
    constructor
    · intro h; simpa only [sub_add_cancel] using pDvdRat_add (sub s) h
    · intro h; simpa only [sub_sub_cancel] using pDvdRat_sub h (sub s)
  rw [height_three_pure_iff hp,height_three_pure_iff hp,eqn,eqn]
  exact coefficient_sign_iff hp (dvd_refl (p^2))

/-- Remove the series factor in the triangular coefficient relation at any index,
using only coefficients strictly below that index. -/
theorem leading_coefficient (s : Bool) {a M : ℕ} (hm : p^a∣M)
    (lower : ∀ k < M, ∀ b≤a, p^b∣k → pDvdRat p (b+3) (coeff k (Q p s))) :
    pDvdRat p (a+3) (coeff M (series s M*Q p s)-coeff M (Q p s)) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ',
    AperyDiagonal.origin,Nat.sub_zero,one_mul,add_sub_cancel_right]
  apply pDvdRat_sum
  intro i hi
  have il := mem_range.mp hi
  let j := i+1
  let v := padicValNat p j
  have smaller : M-j < M := by dsimp [j]; omega
  by_cases big : a≤v
  · have dj := (padicValNat_dvd_iff_le (Nat.succ_ne_zero i)).mpr big
    simpa only [zero_add] using pDvdRat_mul (integral_at_prime (p:=p) s M (AperyGauss.gauss_input s) j)
      (lower _ smaller a le_rfl (Nat.dvd_sub hm dj))
  · have dv : p^v ∣ M-j := Nat.dvd_sub (dvd_trans (pow_dvd_pow p (by omega : v≤a)) hm) pow_padicValNat_dvd
    have z := pDvdRat_mul (series_digit s (i:=j) hm (Nat.succ_ne_zero i) (by omega : v≤a))
      (lower _ smaller v (by omega) dv)
    rwa [show a-padicValNat p j+(v+3)=a+3 by change a-v+(v+3)=_; omega] at z

def FullTower (p : ℕ) (s : Bool) : Prop :=
  ∀ (a n : ℕ), (p:ℤ)^(3*(a+1)) ∣ (u s (n*p^(a+1))).num-(u s (n*p^a)).num

/-- Inversion at the *actual* valuation of M avoids loss when the external
index n is itself a multiple of p. -/
theorem full_iff_coefficients (hp : 7≤p) (s : Bool) :
    FullTower p s ↔ ∀ (M a : ℕ), p^a∣M → pDvdRat p (a+3) (coeff M (Q p s)) := by
  constructor
  · intro full M
    induction M using Nat.strong_induction_on with
    | h M ih =>
      intro b db
      by_cases z : M=0
      · simp [z,Q,obstruction,cart,primitive,delta,exponent,coeff_zero_eq_constantCoeff_apply,pDvdRat_zero]
      let a := padicValNat p M
      obtain ⟨n,hm⟩ := pow_padicValNat_dvd (p:=p) (n:=M)
      have dv : p^a∣M := ⟨n,hm⟩
      have le : b≤a := (padicValNat_dvd_iff_le z).mp db
      have val := pDvdRat_of_int _ (full a n)
      rw [Int.cast_sub,u_integer,u_integer,show n*p^a=M by rw [hm,mul_comm],
        show n*p^(a+1)=p*M by rw [hm,pow_succ']; ring] at val
      have tr := cubic_transport hp s M a dv
      have v := pDvdRat_sub val tr
      rw [sub_sub_cancel] at v
      have div := pDvdRat_div_nat (Fact.out : p.Prime) (pow_pos (Nat.pos_of_ne_zero z) 2)
        (show padicValNat p (M^2) ≤ 2*a by simp [a,padicValNat.pow])
        (show 2*a≤3*(a+1) by omega) v
      have nz : (M:ℚ)≠0 := by exact_mod_cast z
      rw [Nat.cast_pow,mul_div_cancel_left₀ _ (pow_ne_zero _ nz),
        show 3*(a+1)-2*a=a+3 by omega] at div
      have rem := leading_coefficient s dv (fun k hk t _ dt => ih k hk t dt)
      have last := pDvdRat_sub div rem
      rw [sub_sub_cancel] at last
      exact pDvdRat_mono (by omega : b+3≤a+3) last
  · exact fun h a n => diagonal_of_coefficients hp s a n (fun k _ b _ d => h k b d)

/-- For each prime, the complete cubic towers of the two signs are equivalent. -/
theorem full_tower_sign_iff (hp : 7≤p) : FullTower p true ↔ FullTower p false := by
  rw [full_iff_coefficients hp,full_iff_coefficients hp]
  exact ⟨fun h M a d => (coefficient_sign_iff hp d).mp (h M a d),
    fun h M a d => (coefficient_sign_iff hp d).mpr (h M a d)⟩

#print axioms height_three_sign_iff
#print axioms full_iff_coefficients
#print axioms full_tower_sign_iff
end AperyTowerPair
