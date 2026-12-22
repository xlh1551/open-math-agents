import WallflowerTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem wall_sound (H : Verbena e d u k z n X) (big : 65536≤e)
    (check : wallCheck k=true) : False := by
  have clean : ∀ j, j≤k → wallSafe k (z/2^j+1)=true := by
    intro j cut
    exact wall_safe (fun p ok bound => (H.avoid p ok bound).1 j cut) big
  have pos : 0<z := by
    have := H.height
    have bd := Nat.pow_le_pow_right (by decide : 0<2) H.low
    norm_num at bd
    omega
  have yes := wall_reach check H.legal pos H.height H.size le_rfl clean
  have safe := clean 0 (by omega)
  rw [pow_zero,Nat.div_one] at safe
  rw [Nat.sub_self,wallWalk] at yes
  simp only [wallTrial,safe,H.zeros,beq_self_eq_true,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,beq_iff_eq] at yes
  have inv : (z+1)*wallInv (z+1) ≡ 1 [MOD 2^64] := yes.1
  rcases yucca_split H.tail with ⟨y,eq,_⟩|⟨y,eq,legal⟩
  · have := Nat.odd_iff.mp H.odd;omega
  exact wall_tail H big inv (by decide : 15<2^4) (y:=y) (by omega) legal yes.2

#print axioms wall_sound

end FiveSeedForest
