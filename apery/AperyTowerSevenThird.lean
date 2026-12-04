import AperyTowerFinite

namespace AperyTowerFinite
open AperyDiagonal
local instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem seven_test (s : Bool) : passes 7 s := by
  cases s <;> decide +kernel

theorem seven_pure (s : Bool) :
    (7:ℤ)^9 ∣ (u s (7^3)).num-(u s (7^2)).num := pure_of_passes (by decide) s (seven_test s)

#print axioms seven_pure
end AperyTowerFinite
