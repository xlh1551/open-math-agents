import BaptisiaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n f : ℕ} {S : Finset ℕ}

theorem bto_base (D : Data n S) (all : ∀ a : ℕ,a∣f → a%6=1)
    {r : ℕ} (rm : r∈S) (dv : r∣2^(5*f)+1) : r=11 := by
  have res := all _ dvd_rfl
  have idx := index_order (Nat.odd_iff.mpr (show (5*f)%2=1 by omega)) dv
  have alt : r=11 ∨ r=17 ∨ r=19 ∨ r=41 ∨ r=53 ∨ r=79 := by
    rcases D.shape with h|h <;> rw [h] at rm <;> simp only [mem_insert,mem_singleton] at rm <;> omega
  rcases alt with rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  all_goals first | rw [order_17] at idx | rw [order_19] at idx |
    rw [order_41] at idx | rw [order_53] at idx | rw [order_79] at idx
  all_goals omega

theorem bto_order : orderOf (-2:ZMod 121)=55 := by
  have earlier : ∀ j : Fin 55, 0<j.val → (-2:ZMod 121)^j.val≠1 := by decide +kernel
  exact (orderOf_eq_iff (by decide : 0<55)).mpr
    ⟨by decide +kernel, fun j hj => earlier ⟨j,hj⟩⟩

theorem bto_eleven (all : ∀ a : ℕ,a∣f → a%6=1) : ¬121∣2^(5*f)+1 := by
  intro dv
  have res := all _ dvd_rfl
  have idx := index_order (Nat.odd_iff.mpr (show (5*f)%2=1 by omega)) dv
  rw [bto_order] at idx
  have := all 11 (by omega)
  omega

#print axioms bto_base
#print axioms bto_order
#print axioms bto_eleven

end FiveSeedForest
