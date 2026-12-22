import QuamoclitShift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def QmPhase (w q : ℕ) : Prop :=
  q%15≠0 ∧ q%15≠7 ∧ q%15≠14 ∧ q%5≠0 ∧ (q+12)%15≠(3*2^w)%15

theorem qm_table : ∀ i∈List.range 4, ∀ r∈[1,3],
    QmPhase ((r+i+2)%4) (2^r*(2^i-1)^2+1) ∧
    QmPhase ((i+2)%4) ((2^i-1)^2+2^r) := by
  unfold QmPhase
  decide +kernel

theorem qm_change (H : QmPhase b a) (hm : w%4=b) (md : q ≡ a [MOD 15]) :
    QmPhase w q := by
  have cm : 2^w ≡ 2^b [MOD 15] := by rw [Nat.ModEq,nerine_cycle w,hm]
  have mult := cm.mul_left 3
  unfold Nat.ModEq at md mult
  unfold QmPhase at H ⊢
  omega

theorem qm_lower (H : Sweetpea e d j h u g m q) (oh : h%2=1) (wm : m=w+2) :
    q%2=1 ∧ QmPhase w q := by
  obtain ⟨phase,odd,_,md⟩ := glad_phase H oh
  have ou := Nat.odd_iff.mp H.odd
  have cu : 2^u ≡ 2^(u%4) [MOD 15] := nerine_cycle u
  have table := (qm_table _ (List.mem_range.mpr (Nat.mod_lt j (by decide : 0<4)))
    (u%4) (by simp;omega)).1
  refine ⟨odd,qm_change table ?_ (md.trans ((cu.mul_right _).add_right _))⟩
  omega

#print axioms qm_table
#print axioms qm_change
#print axioms qm_lower

end FiveSeedForest
