import QuillRead

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem quill_shift (H : QuillPath p) (i : ℕ) :
    ∃ y l : ℕ, QuillPath y ∧ l≤4 ∧ (p-1)/2^i=(y-1)/2^l := by
  induction i using Nat.strong_induction_on generalizing p with
  | h i ih =>
    by_cases small : i≤4
    · exact ⟨p,i,H,small,rfl⟩
    obtain ⟨v,x,link,phase,unit,child⟩ := quill_unfold H
    have xp := unit.1
    by_cases high : 5≤v
    · obtain ⟨y,path,_,eq⟩ := quill_strip link phase unit child high
      obtain ⟨b,m,ln,ph,_,_⟩ := quill_unfold path
      have even : 2∣y+1 := by
        rw [ln]
        exact dvd_trans (pow_dvd_pow 2 (show 1≤b by omega)) (dvd_mul_right _ _)
      rw [show i=4+(1+(i-5)) by omega,pow_add,←Nat.div_div_eq_div_mul,
        pow_add,←Nat.div_div_eq_div_mul,show (p-1)/2^4/2^1=(y-1)/2^1 by omega,
        Nat.div_div_eq_div_mul,←pow_add]
      exact ih _ (by omega) path
    have drop : (p-1)/2^v=x-1 := by
      rw [show v=1 by omega] at link ⊢
      omega
    rw [show i=v+(i-v) by omega,pow_add,←Nat.div_div_eq_div_mul,drop]
    exact ih _ (by omega) child

#print axioms quill_shift

end FiveSeedForest
