import QuamoclitResidue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem qm_upper (H : EustData e d f x j h u t m q) (wm : m=w+2) :
    q%2=1 ∧ QmPhase w q := by
  have phase : m%4=j%4 := by have := H.scale;have := H.oh;omega
  have ou := H.time
  have cu : 2^u ≡ 2^(u%4) [MOD 15] := nerine_cycle u
  have dm : d ≡ 1 [MOD 15] := by
    have := nerine_fifteen H.legal
    have := H.high.big
    rw [Nat.ModEq]
    omega
  have cut : 2^j-d ≡ 2^(j%4)-1 [MOD 15] := by
    apply Nat.ModEq.add_right_cancel dm
    rw [Nat.sub_add_cancel H.high.below.le,Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
    exact nerine_cycle j
  have md := (cut.pow 2).add cu
  rw [H.hu,H.high.first] at md
  have dq := dm.mul_right q
  rw [one_mul] at dq
  have qr := dq.symm.trans md
  rw [←H.hu] at qr
  have table := (qm_table _ (List.mem_range.mpr (Nat.mod_lt j (by decide : 0<4)))
    (u%4) (by simp;omega)).2
  exact ⟨H.high.oq,qm_change table (by omega) qr⟩

#print axioms qm_upper

end FiveSeedForest
