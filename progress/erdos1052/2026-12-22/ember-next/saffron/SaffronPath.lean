import SaffronShift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem saffron_path (F : NettleForest) (path : ∀p∈F.nodes,(F.kids p).card≤1)
    (dm : d∈F.nodes) (i : ℕ) :
    ∃ y l : ℕ, (y=1 ∨ y∈F.nodes) ∧ (d-1)/2^i+1=2^l*y := by
  induction d using Nat.strong_induction_on generalizing i with
  | h d ih =>
    have dp := F.large d dm
    by_cases zero : i=0
    · exact ⟨d,0,Or.inr dm,by simp [zero,Nat.sub_add_cancel (show 1≤d by omega)]⟩
    obtain ⟨v,x,link,lt,hx⟩ := nettle_step F path dm
    have vp : 1≤v := by
      by_contra! bad
      rw [show v=0 by omega,pow_zero,one_mul] at link
      omega
    by_cases le : i≤v
    · refine ⟨x,v-i,hx,saffron_round (by omega) (by omega) ?_⟩
      rw [←mul_assoc,←pow_add,Nat.add_sub_of_le le,link]
    rw [saffron_step (by omega) vp link (by omega : v ≤ i)]
    rcases hx with rfl|xm
    · exact ⟨1,0,Or.inl rfl,by simp⟩
    exact ih x lt xm (i-v)

#print axioms saffron_path

end FiveSeedForest
