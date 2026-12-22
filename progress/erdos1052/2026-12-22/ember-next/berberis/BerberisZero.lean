import BerberisRelative

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem berberis_ratio {G : Finset ℕ} (high : 252≤Nat.log 2 N)
    (small : k^2*2^30*G.card ≤ Nat.log 2 N) :
    k*(asterSet 1 N G).card ≤ Nat.count Nat.Prime (N+1) := by
  have tp : 0<Nat.log 2 N := by omega
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  apply Nat.le_of_mul_le_mul_left _ tp
  let t := Nat.log 2 N
  calc
    _ = k^2*(t*(asterSet 1 N G).card^2) := by unfold t; ring
    _ ≤ k^2*(2^30*G.card*(anisePi N)^2) := Nat.mul_le_mul_left _ (berberis_relative G high)
    _ = k^2*2^30*G.card*(anisePi N)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ small

theorem berberis_zero (G : ℕ → Finset ℕ)
    (small : ∀ c : ℕ, ∃ B, ∀ N≥B,c*(G N).card ≤ Nat.log 2 N) (k : ℕ) :
    ∃ B, ∀ N≥B,k*(asterSet 1 N (G N)).card ≤ Nat.count Nat.Prime (N+1) := by
  obtain ⟨B,le⟩ := small (k^2*2^30)
  refine ⟨max B (2^252),fun N hn => berberis_ratio ?_ (le N ((le_max_left _ _).trans hn))⟩
  exact Nat.le_log_of_pow_le (by decide) ((le_max_right _ _).trans hn)

#print axioms berberis_ratio
#print axioms berberis_zero

end FiveSeedForest
