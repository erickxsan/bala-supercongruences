import AperyTowerPropagation
import AperyTowerSevenThird

namespace AperyDiagonal
open AperyTowerMatrix AperyTowerPair PowerSeries AperyExpTransport OeisA363986Part23

/-- One pure test at p³ suffices for every index and both signs. -/
theorem height_three_of_positive_pure {p : ℕ} [Fact p.Prime] (hp : 7≤p)
    (test : (p:ℤ)^9∣(u true (p^3)).num-(u true (p^2)).num) (s : Bool) (n : ℕ) :
    (p:ℤ)^9∣(u s (n*p^3)).num-(u s (n*p^2)).num := by
  have h (a : ℕ) (lt : a < 3) :
      (p:ℤ)^(3*(a+1))∣(u s (p^(a+1))).num-(u s (p^a)).num := by
    interval_cases a
    · simpa using height_one_dvd hp s 1
    · simpa using height_two_dvd hp s 1
    · cases s
      · exact (height_three_sign_iff hp).mp test
      · exact test
  exact all_of_pure hp s 3 h 2 (by decide) n

theorem height_three_seven (s : Bool) (n : ℕ) :
    (7:ℤ)^9 ∣ (u s (n*7^3)).num-(u s (n*7^2)).num := by
  letI : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  exact height_three_of_positive_pure (p:=7) (by decide) (AperyTowerFinite.seven_pure true) s n

#print axioms height_three_of_positive_pure
#print axioms height_three_seven
end AperyDiagonal
