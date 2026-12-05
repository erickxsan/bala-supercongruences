import AperyIterateTransport
import AperyTowerEquivalence
import AperyTower

namespace AperyIterate
open PowerSeries Finset AperyDiagonal AperyExpTransport AperyTowerTransport AperyTowerPure
open OeisA363986Part23
open scoped PowerSeries

variable {p : ℕ} [Fact p.Prime]

private theorem primitive_digit (hp : 7≤p) (s : Bool) {k b : ℕ} (dk : p^b∣k) :
    pDvdRat p (b+3) (coeff k (primitive p s)) := by
  by_cases z : k=0
  · simp [z,primitive,pDvdRat_zero]
  have le := (padicValNat_dvd_iff_le z).mp dk
  exact pDvdRat_mono (by omega) (primitive_bound hp s k)

/-- The single diagonal controls every iterate, including iterates divisible by p. -/
theorem iterate_of_full (hp : 7≤p) (s : Bool) (full : AperyTowerPair.FullTower p s)
    {m : ℕ} (hm : 0 < m) (M a : ℕ) (dM : p^a∣M) :
    pDvdRat p (3*(a+1)) (c s m (p*M)-c s m M) := by
  let pn := (Fact.out : p.Prime).ne_zero
  let J := iterateObstruction p pn s m
  have digit (k b : ℕ) (dk : p^b∣k) : pDvdRat p (b+3) (coeff k J) := by
    have h := primitive_digit hp s dk
    have j := (AperyTowerPair.full_iff_coefficients hp s).mp full k b dk
    change pDvdRat p (b+3) (coeff k (obstruction p pn s)) at j
    simp only [J,iterateObstruction,map_add,coeff_C_mul,map_sub]
    have scaled := pDvdRat_mul (pDvdRat_of_int_zero p (m:ℤ)) (pDvdRat_sub j h)
    exact pDvdRat_add h (by simpa only [Int.cast_natCast,zero_add] using scaled)
  have dK : p^a∣m*M := dvd_mul_of_dvd_right dM m
  have bound : pDvdRat p (a+3) (coeff M (series s (m*M)*J)) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply pDvdRat_sum
    intro i _
    by_cases large : p^a∣i
    · simpa only [zero_add] using
        pDvdRat_mul (integral_at_prime (p:=p) s (m*M) (AperyGauss.gauss_input s) i)
          (digit _ a (Nat.dvd_sub dM large))
    · have nz : i≠0 := fun z => large (z ▸ dvd_zero _)
      let v := padicValNat p i
      have vl : v≤a := by
        by_contra! h
        exact large ((padicValNat_dvd_iff_le nz).mpr (Nat.le_of_lt h))
      have dv : p^v∣M-i := Nat.dvd_sub (dvd_trans (pow_dvd_pow p vl) dM) pow_padicValNat_dvd
      have t := pDvdRat_mul (series_digit s dK nz vl) (digit _ v dv)
      rwa [show a-padicValNat p i+(v+3)=a+3 by change a-v+(v+3)=_; omega] at t
  have mass := pDvdRat_of_int (M:ℤ) (show (p:ℤ)^a∣(M:ℤ) by exact_mod_cast dM)
  have z := pDvdRat_mul (pDvdRat_pow mass 2) bound
  have bd := pDvdRat_add (cubic_transport_iterate hp s hm M a dM)
    (pDvdRat_mono (show 3*(a+1)≤2*a+(a+3) by omega) z)
  simpa only [J,pn,Int.cast_natCast,sub_add_cancel] using bd

theorem tower_dvd_iterate {p : ℕ} [Fact p.Prime] (hp : 7≤p) (s : Bool)
    (m n r : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (p:ℤ)^(3*r) ∣ (c s m (n*p^r)).num - (c s m (n*p^(r-1))).num := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  simp only [Nat.add_one_sub_one]
  have pp := (Fact.out : p.Prime).pos
  apply int_dvd_of_pDvdRat
  rw [Int.cast_sub,c_integer s hm (by positivity),c_integer s hm (by positivity),
    show n*p^(a+1)=p*(n*p^a) by rw [pow_succ]; ring]
  apply iterate_of_full hp s _ hm _ _ (dvd_mul_left _ _)
  intro b k
  simpa using tower_dvd hp s k (b+1) (by omega)

#print axioms tower_dvd_iterate
end AperyIterate
