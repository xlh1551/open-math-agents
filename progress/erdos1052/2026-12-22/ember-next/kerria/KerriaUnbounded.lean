import KerriaCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kerria_unbounded (N : ℕ) :
    ∃ e : ℕ, N<e ∧ KerriaGood (N+3) e := by
  obtain ⟨E,size,hit⟩ := kerria_count (show 3≤N+3 by omega)
  have card : 0<E.card := by rw [size];positivity
  obtain ⟨e,he⟩ := Finset.card_pos.mp card
  obtain ⟨lo,_,good⟩ := hit e he
  have := le_primorial_self (n:=N+3)
  unfold kerriaM at lo
  exact ⟨e,by omega,good⟩

#print axioms kerria_unbounded

end FiveSeedForest
