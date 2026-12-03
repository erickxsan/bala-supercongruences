import AperyLiftTest

namespace AperyDiagonal
open AperyLogBlocks

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem lift_table : ∀ i : Fin 128, (7 ≤ i.val) → Nat.Prime i.val →
    (i.val:ℤ)^2 ∣ (liftPrefix (i.val-1)).acc := by decide +kernel

theorem height_two_below_128 {p : ℕ} [Fact p.Prime] (hp : 7≤p) (bound : p<128)
    (s : Bool) (n : ℕ) : (p:ℤ)^6 ∣ (u s (n*p^2)).num-(u s (n*p)).num :=
  height_two_of_prefix hp (lift_table ⟨p,bound⟩ hp Fact.out) s n

#print axioms height_two_below_128
end AperyDiagonal

