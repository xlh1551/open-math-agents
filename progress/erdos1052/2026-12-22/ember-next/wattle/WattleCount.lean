import WattleWeights

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem wattle_count (k r : ℕ) :
    16*89^k*(wattleWords r k).card≤wattleWeight r*117^k := by
  induction k using Nat.strong_induction_on generalizing r with
  | h k ih =>
    by_cases good : 1≤r ∧ r≤5
    · by_cases small : k<12
      · exact wattle_early good.1 good.2 small
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 12≤k)
      have one := wattle_scale (n:=n) (i:=11) (j:=1) (by decide)
        (ih (n+11) (by omega) ((4*(r+1))%7))
      have five := wattle_scale (n:=n) (i:=7) (j:=5) (by decide)
        (ih (n+7) (by omega) ((2*(r+1))%7))
      have nine := wattle_scale (n:=n) (i:=3) (j:=9) (by decide)
        (ih (n+3) (by omega) ((r+1)%7))
      have strip := wattle_scale (n:=n) (i:=0) (j:=12) (by decide)
        (ih (n+0) (by omega) r)
      apply (Nat.mul_le_mul_left _ (wattle_card_step r n)).trans
      rw [mul_add,mul_add,mul_add]
      apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add one five) nine) strip).trans
      rw [←add_mul,←add_mul,←add_mul,pow_add 117 n 12,mul_comm (117^n),←mul_assoc]
      exact Nat.mul_le_mul_right _ (wattle_row good.1 good.2)
    rw [wattle_blank good,card_empty,mul_zero]
    exact Nat.zero_le _

#print axioms wattle_count

end FiveSeedForest
