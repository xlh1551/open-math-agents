import XylosmaRead

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem xylosma_table : ∀ i∈List.range 4, ∀ a∈[1,3], ∀ b∈List.range 4,
    (b+2)%4=(a+i)%4 → 2^a*(2^i-1)^2+1 ≡ 3*2^b [MOD 15] →
    (2*2^b)^2 ≡ 1 [MOD 15] → False := by
  decide +kernel

theorem xylosma_exclude (H : Sweetpea e d j h u g m q) (oh : h%2=1) (mp : 2≤m)
    (qr : q ≡ 3*2^(m-2) [MOD 15]) (sq : (2*2^(m-2))^2 ≡ 1 [MOD 15]) : False := by
  obtain ⟨phase,_,_,md⟩ := glad_phase H oh
  have ou := Nat.odd_iff.mp H.odd
  have cu : 2^u ≡ 2^(u%4) [MOD 15] := nerine_cycle u
  have cw : 2^(m-2) ≡ 2^((m-2)%4) [MOD 15] := nerine_cycle (m-2)
  apply xylosma_table _ (List.mem_range.mpr (Nat.mod_lt j (by decide : 0<4)))
    (u%4) (by simp;omega) _ (List.mem_range.mpr (Nat.mod_lt (m-2) (by decide : 0<4)))
  · omega
  · exact ((cu.symm.mul_right _).add_right _).trans (md.symm.trans (qr.trans (cw.mul_left 3)))
  exact ((cw.symm.mul_left 2).pow 2).trans sq

#print axioms xylosma_table
#print axioms xylosma_exclude

end FiveSeedForest
