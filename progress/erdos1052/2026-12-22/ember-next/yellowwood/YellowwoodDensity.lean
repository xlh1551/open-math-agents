import YellowwoodProgression

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yellow_uniform (pos : 0<D) (E : ℕ) (step : D^9≤N)
    (long : 2^4850*A^81<N) :
    A*(ylangSlice E D (2*Nat.log 2 N) N).card<N := by
  have count := yellow_step_bound pos E step
  have twice := Nat.pow_lt_pow_left long (by decide : (2:ℕ)≠0)
  rw [mul_pow,←pow_mul,←pow_mul,mul_comm] at twice
  apply (Nat.pow_lt_pow_iff_left (by decide : (162:ℕ)≠0)).mp
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ count).trans_lt
  rw [←mul_assoc,show N^162=N^2*N^160 by rw [←pow_add]]
  have np : 0<N := by omega
  exact Nat.mul_lt_mul_of_pos_right twice (by positivity)

theorem yellow_gap (pos : 0<D) (E : ℕ) (np : 0<N)
    (long : 2^9700*D^45<N^7) :
    ∃i : ℕ, i<N ∧ ¬YlangBad (E+D*i) (2*Nat.log 2 N) := by
  by_contra! no
  have eq : ylangSlice E D (2*Nat.log 2 N) N=range N := by
    apply filter_eq_self.mpr
    intro i hi
    exact no i (mem_range.mp hi)
  have count := yellow_progression pos E np (le_refl (2*Nat.log 2 N))
  rw [eq,card_range] at count
  have lt := Nat.mul_lt_mul_of_pos_right long (by positivity : 0<N^155)
  rw [←pow_add] at lt
  exact lt.not_ge count

#print axioms yellow_uniform
#print axioms yellow_gap

end FiveSeedForest
