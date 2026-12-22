import NerineFailure

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem orchid_strip (H : WattlePath p) (i : ℕ) :
    ∃ y l : ℕ, WattlePath y ∧ l≤12 ∧ (p-1)/2^i=(y-1)/2^l := by
  induction i using Nat.strong_induction_on generalizing p with
  | h i ih =>
    by_cases small : i≤12
    · exact ⟨p,i,H,small,rfl⟩
    obtain ⟨v,x,link,phase,child⟩ := wattle_unfold H
    have xp := wattle_state child
    by_cases high : 13≤v
    · obtain ⟨y,path,_,eq⟩ := wattle_strip H link phase child high
      obtain ⟨b,m,ln,ph,_⟩ := wattle_unfold path
      have even : 2∣y+1 := by
        rw [ln]
        exact dvd_trans (pow_dvd_pow 2 (show 1≤b by omega)) (dvd_mul_right _ _)
      rw [show i=12+(1+(i-13)) by omega,pow_add,←Nat.div_div_eq_div_mul,
        pow_add,←Nat.div_div_eq_div_mul,show (p-1)/2^12/2^1=(y-1)/2^1 by omega,
        Nat.div_div_eq_div_mul,←pow_add]
      exact ih _ (by omega) path
    have drop : (p-1)/2^v=x-1 := by
      rcases (show v=1 ∨ v=5 ∨ v=9 by omega) with rfl|rfl|rfl <;> omega
    rw [show i=v+(i-v) by omega,pow_add,←Nat.div_div_eq_div_mul,drop]
    exact ih _ (by omega) child

#print axioms orchid_strip

end FiveSeedForest
