import ScillaSeven

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem scilla_table : ∀ p∈oxalList, ∀ c∈[0,240], ∀ r∈List.range 7,
    0<r → (p+c)/2∈oxalList → (7*(p+c)+r)%32=0 → p+c=123 ∧ r=3 := by
  decide +kernel

theorem scilla_window (hp : p%240∈oxalList) (hh : p/2%240∈oxalList)
    (floor : p=32*V/7) (ne : V%7≠0) : V%15=12 := by
  let r := 32*V%7
  have sum : r+7*p=32*V := by rw [floor];exact Nat.mod_add_div _ _
  have rp : 0<r := by unfold r;omega
  have rt : r<7 := Nat.mod_lt _ (by decide)
  have aux : p%480=123 ∧ r=3 := by
    have pp : p%480/2∈oxalList := by rwa [show p%480/2=p/2%240 by omega]
    rcases (by omega : p%480=p%240+0 ∨ p%480=p%240+240) with h|h
    · rw [h] at pp ⊢
      exact scilla_table _ hp 0 (by simp) r (List.mem_range.mpr rt) rp pp (by omega)
    rw [h] at pp ⊢
    exact scilla_table _ hp 240 (by simp) r (List.mem_range.mpr rt) rp pp (by omega)
  omega

#print axioms scilla_table
#print axioms scilla_window

end FiveSeedForest
