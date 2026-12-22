import WattleCover

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def wattleWeight : ℕ → ℕ
  | 1 => 194
  | 2 => 213
  | 3 => 227
  | 4 => 82
  | 5 => 244
  | _ => 0

theorem wattle_row (lo : 1≤r) (hi : r≤5) :
    89^1*117^11*wattleWeight ((4*(r+1))%7) +
    89^5*117^7*wattleWeight ((2*(r+1))%7) +
    89^9*117^3*wattleWeight ((r+1)%7) +
    89^12*117^0*wattleWeight r ≤ wattleWeight r*117^12 := by
  interval_cases r <;> decide

def wattleSeed : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | k+4 => wattleSeed (k+3)+wattleSeed k

theorem wattle_seed (k : ℕ) : (ivyBase k).card≤wattleSeed k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k<4
    · interval_cases k <;> rw [ivyBase,card_range] <;> decide
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4≤k)
    rw [ivyBase,wattleSeed]
    apply (card_union_le _ _).trans
    exact Nat.add_le_add (card_image_le.trans (ih (n+3) (by omega)))
      (card_image_le.trans (ih n (by omega)))

theorem wattle_early (lo : 1≤r) (hi : r≤5) (small : k<12) :
    16*89^k*(wattleWords r k).card≤wattleWeight r*117^k := by
  have low : 82≤wattleWeight r := by interval_cases r <;> decide
  have seed : 16*89^k*wattleSeed k≤82*117^k := by interval_cases k <;> decide
  have size := (card_le_card (wattle_sub r k)).trans (wattle_seed k)
  exact (Nat.mul_le_mul_left _ size).trans (seed.trans (Nat.mul_le_mul_right _ low))

theorem wattle_scale (len : i+j=12) (bd : 16*89^(n+i)*D≤R*117^(n+i)) :
    16*89^(n+12)*D≤89^j*117^i*R*117^n := by
  calc
    _ = 89^j*(16*89^(n+i)*D) := by rw [←len,pow_add,pow_add,pow_add];ring
    _ ≤ 89^j*(R*117^(n+i)) := Nat.mul_le_mul_left _ bd
    _ = _ := by rw [pow_add];ring

#print axioms wattle_row
#print axioms wattle_seed
#print axioms wattle_early
#print axioms wattle_scale

end FiveSeedForest
