import YamBounds

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zizia_table :
    ∀ x∈oxalList, ∀ y∈oxalList, ∀ a∈[1,2],
    let b := x+y+a
    ¬ ((b%15=10 ∧ (b%16=1 ∨ b%16=15)) ∨
      (b%15=4 ∧ (b%16=1 ∨ b%16=9)) ∨ (b%15=2 ∧ b%16=4)) := by
  decide +kernel

theorem zizia_pair (hx : x%240 ∈ oxalList) (hy : y%240 ∈ oxalList)
    (ap : 1≤a) (atop : a≤2) (eq : b=x+y+a)
    (hit : (b%15=10 ∧ (b%16=1 ∨ b%16=15)) ∨
      (b%15=4 ∧ (b%16=1 ∨ b%16=9)) ∨ (b%15=2 ∧ b%16=4)) : False := by
  have la : a∈[1,2] := by simp;omega
  have rem : (x%240+y%240+a)%15=b%15 := by omega
  have rem' : (x%240+y%240+a)%16=b%16 := by omega
  have bad := zizia_table _ hx _ hy _ la
  dsimp only at bad
  rw [rem,rem'] at bad
  exact bad hit

#print axioms zizia_table
#print axioms zizia_pair

end FiveSeedForest
