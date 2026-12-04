import AperyTowerBilateralReduction
import AperyTowerThird

namespace AperyDiagonal
open AperyTowerMatrix AperyTowerPair AperyTowerPure AperyTowerEndpoint OeisA363986Part23

/-- With the symmetric denominator form, cubic congruences of the single
bilateral endpoint suffice to close both towers, for every external index. -/
theorem tower_dvd_of_bilateral {p : ℕ} [Fact p.Prime] (hp : 7≤p)
    (endpoint : ∀ a, pDvdRat p (3*(a+1)) (endpointMass p (a+1)-endpointMass p a))
    (s : Bool) (n r : ℕ) (hr : 1≤r) :
    (p:ℤ)^(3*r)∣(u s (n*p^r)).num-(u s (n*p^(r-1))).num := by
  have strong (a : ℕ) : TreeBound true p a (3*(a+1)) 0 := by
    induction a with
    | zero =>
      have weak := tree_initial hp true
      exact promote_origin true 0 weak (origin_of_bilateral hp 0 weak (endpoint 0))
    | succ a ih =>
      have weak := tree_advance hp true a ih
      exact promote_origin true (a+1) weak (origin_of_bilateral hp _ weak (endpoint _))
  have full : FullTower p true := (full_iff_coefficients hp true).mpr fun M a dvd =>
    coefficient_of_tree_bound hp true a (strong a) dvd
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  cases s
  · exact ((full_tower_sign_iff hp).mp full) a n
  · exact full a n

/-- At height three the first two pure tests are already known. A single
cubic congruence for the bilateral boundary at p³ and p² suffices. -/
theorem height_three_of_bilateral {p : ℕ} [Fact p.Prime] (hp : 7≤p)
    (endpoint : pDvdRat p 9 (endpointMass p 3-endpointMass p 2)) (s : Bool) (n : ℕ) :
    (p:ℤ)^9∣(u s (n*p^3)).num-(u s (n*p^2)).num := by
  have lower := bounds_of_pure hp true 2 (by
    intro a lt
    interval_cases a
    · simpa using height_one_dvd hp true 1
    · simpa using height_two_dvd hp true 1)
  have weak := tree_advance hp true 1 (lower 1 (by decide))
  have strong := promote_origin true 2 weak (origin_of_bilateral hp 2 weak endpoint)
  apply height_three_of_positive_pure hp _ s n
  have pure := diagonal_of_coefficients hp true 2 1 (by
    intro k hk b hb dvd
    by_cases le : b<2
    · exact coefficient_of_tree_bound hp true b (lower b le) dvd
    · obtain rfl : b=2 := by omega
      exact coefficient_of_tree_bound hp true 2 strong dvd)
  simpa only [one_mul] using pure

#print axioms height_three_of_bilateral
#print axioms tower_dvd_of_bilateral
end AperyDiagonal

