import XylosmaNested

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem xylosma_read (H : Waterlily d j h m q)
    (val : q=2^(m-2)+z) (odd : z%2=1) (close : z^3≤2*2^(m-2)) :
    q ≡ 3*2^(m-2) [MOD 15] ∧ (2*2^(m-2))^2 ≡ 1 [MOD 15] := by
  let W := 2^(m-2)
  let v := 3+2*(m-2)
  let N := 8*W^2+4*W*z-z^2
  have mp := H.high
  have wp : 0<W := by unfold W;positivity
  have zp : 0<z := by omega
  have rp : 2^v=8*W^2 := by
    unfold v W
    rw [pow_add,mul_comm 2 (m-2),pow_mul]
    rfl
  obtain ⟨nv,lo,hi⟩ := xylosma_interval wp zp close (show N=8*W^2+4*W*z-z^2 from rfl)
  change q=W+z at val
  rw [←rp,←val] at lo hi
  have eq := H.read v N (by unfold v;omega) lo hi
  rw [rp] at eq
  have hp : 2≤2^h := Nat.pow_le_pow_right (by decide : 0<2)
    (show 1≤h by have := H.phase;omega)
  obtain ⟨Y,he,sum,top⟩ := xylosma_decompose wp zp close hp nv eq
  have md : 2^h ≡ 2 [MOD 15] := by rw [Nat.ModEq,nerine_cycle,H.phase];rfl
  rw [val]
  exact xylosma_phase H.legal (i:=j-h-v) rfl (pow_succ' 2 (m-2)).symm odd sum top md he

#print axioms xylosma_read

end FiveSeedForest
