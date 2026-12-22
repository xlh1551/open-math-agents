import BerberisGaps

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem berberis_factor {G : Finset ℕ} (le : ∀g∈G,g≤t)
    (tp : 0<t) (gp : 0<G.card) : (1+64*asterSum G)^2 ≤ 2^26*(t:ℚ)*G.card := by
  have sq := berberis_cauchy le
  have low : (1:ℚ)≤(t:ℚ)*G.card := by
    exact_mod_cast (show 1≤t*G.card from Nat.mul_pos tp gp)
  have pos := sq_nonneg (1-64*asterSum G)
  linarith

theorem berberis_slice (E : ℕ) {G : Finset ℕ} (high : 252≤t) (low : 2^t≤N)
    (le : ∀g∈G,g≤t) :
    t^3*(asterSet E N G).card^2 ≤ 2^26*N^2*G.card := by
  by_cases ne : G.Nonempty
  · have gp := card_pos.mpr ne
    have tp : 0<t := by omega
    have pos : (0:ℚ)<t := by exact_mod_cast tp
    have sq := pow_le_pow_left₀ (by positivity) (aster_arbitrary E G high low) 2
    rw [mul_pow,mul_pow] at sq
    have step := sq.trans (mul_le_mul_of_nonneg_left (berberis_factor le tp gp) (sq_nonneg _))
    have out : (t:ℚ)^3*(asterSet E N G).card^2 ≤ 2^26*(N:ℚ)^2*G.card := by
      apply le_of_mul_le_mul_left _ pos
      convert step using 1 <;> ring
    exact_mod_cast out
  rw [not_nonempty_iff_eq_empty.mp ne]
  simp [asterSet]

#print axioms berberis_factor
#print axioms berberis_slice

end FiveSeedForest
