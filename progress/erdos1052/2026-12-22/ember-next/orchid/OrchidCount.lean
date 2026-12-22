import OrchidWitness

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem orchid_window (pp : p.Prime) (le : p≤M) :
    Nat.log 2 (p^2)<2*(Nat.log 2 M+1) := by
  have lo := Nat.pow_log_le_self 2 (show p^2≠0 by have := pp.pos;positivity)
  have hi := Nat.pow_lt_pow_left
    (le.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1<2) M)) (by decide : (2:ℕ)≠0)
  rw [←pow_mul,mul_comm _ 2] at hi
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (lo.trans_lt hi)

theorem orchid_count (T : Finset ℕ) (bad : ∀p∈T, OrchidBad p)
    (le : ∀p∈T, p≤M) :
    T.card≤(orchidCodes (2*(Nat.log 2 M+1))).card := by
  let N := 2*(Nat.log 2 M+1)
  have witnesses (p : ℕ) (hp : p∈T) := orchid_witness (bad p hp)
    (orchid_window (bad p hp).1 (le p hp))
  have aux : ∀ p : ℕ, ∃ c : ℕ × ℕ × ℕ × ℕ, p∈T → c∈orchidCodes N ∧ OrchidFor p c := by
    intro p
    by_cases mem : p∈T
    · obtain ⟨c,hc,ok⟩ := (witnesses p mem).2
      exact ⟨c,fun _ => ⟨hc,ok⟩⟩
    exact ⟨(0,0,0,0),fun h => (mem h).elim⟩
  choose f hf using aux
  apply card_le_card_of_injOn f
  · intro p hp
    exact (hf p hp).1
  intro p hp r hr eq
  have a := (hf p hp).2
  have b := (hf r hr).2
  rw [eq] at a
  rcases lt_trichotomy p r with lt|same|gt
  · exact (orchid_collision (bad p hp).1 (bad r hr).1 (witnesses p hp).1 lt a b).elim
  · exact same
  exact (orchid_collision (bad r hr).1 (bad p hp).1 (witnesses r hr).1 gt b a).elim

#print axioms orchid_window
#print axioms orchid_count

end FiveSeedForest
