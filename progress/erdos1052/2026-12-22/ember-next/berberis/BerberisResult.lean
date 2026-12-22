import BerberisMoving

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem berberis_moving_bound (G : ℕ → Finset ℕ) (eq : t=Nat.log 2 N)
    (high : 252≤t/2) (large : k≤t/2) (small : ∀s≥t/2,(48*k)^2*2^26*(G s).card ≤ s) :
    k*(berberisMoving N G).card ≤ anisePi N := by
  have nz : N≠0 := by intro z; rw [z] at eq; simp at eq; omega
  have low : 2^t ≤ N := by rw [eq]; exact Nat.pow_log_le_self 2 nz
  have up : N < 2^(t+1) := by rw [eq]; exact Nat.lt_pow_succ_log_self (by decide) N
  have le := Nat.mul_le_mul_left (6*k*t) (berberis_cover N G eq)
  rw [mul_add] at le
  have cap := le.trans (Nat.add_le_add (berberis_first high large) (berberis_tail G high small))
  have pi := anise_pi (by omega) low up
  have tp : 0<t := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<6*t)
  calc
    _ = 6*k*t*(berberisMoving N G).card := by ring
    _ ≤ 2^t+2^t := cap
    _ ≤ 3*t*anisePi N+3*t*anisePi N := Nat.add_le_add (low.trans pi) (low.trans pi)
    _ = _ := by ring

theorem berberis_moving_zero (G : ℕ → Finset ℕ)
    (small : ∀ c : ℕ, ∃ B, ∀ s≥B,c*(G s).card ≤ s) (k : ℕ) :
    ∃ B, ∀ N≥B,k*(berberisMoving N G).card ≤ Nat.count Nat.Prime (N+1) := by
  obtain ⟨B,le⟩ := small ((48*k)^2*2^26)
  refine ⟨2^(2*max 252 (max B k)),fun N hn => ?_⟩
  have := Nat.le_log_of_pow_le (by decide : 1<2) hn
  exact berberis_moving_bound G rfl (by omega) (by omega) (fun s hs => le s (by omega))

#print axioms berberis_moving_bound
#print axioms berberis_moving_zero

end FiveSeedForest
