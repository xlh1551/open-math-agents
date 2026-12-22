import WallflowerReach

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem wall_tail {I : ℕ} (H : Verbena e d u k z n X) (big : 65536≤e)
    (inv : (z+1)*I ≡ 1 [MOD 2^64]) (sm : x<2^b)
    (hit : X=x+2^b*y) (legal : Ivy y)
    (yes : wallTail k z (verbenaV k z) I (min (2*k+8) 64) f b x=true) : False := by
  induction f generalizing x b y with
  | zero => rw [wallTail] at yes;contradiction
  | succ f ih =>
    have rem : X%2^b=x := by
      rw [hit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sm]
    have safe : wallSafe k (2^b-x)=true := by
      rw [←rem]
      exact wall_safe (fun p ok bound => (H.avoid p ok bound).2 b) big
    let M := min (min (2*k+8) 64) (b+verbenaV k z)
    have md : X ≡ x [MOD 2^b] := by unfold Nat.ModEq;rwa [Nat.mod_eq_of_lt sm]
    have good := H.test I b x M inv md (by unfold M;omega) (by unfold M;omega)
      (by unfold M;omega)
    unfold M at good
    rw [wallTail] at yes
    simp only [safe,good,Bool.not_true,Bool.false_or,Bool.and_eq_true] at yes
    rcases yucca_split legal with ⟨t,rfl,ht⟩|⟨t,rfl,ht⟩
    · apply ih (x:=x) (b:=b+1) (y:=t) _ _ ht yes.1.2
      · rw [pow_succ];omega
      rw [hit,pow_succ];ring
    apply ih (x:=x+2^b*15) (b:=b+4) (y:=t) _ _ ht yes.2
    · rw [pow_add,show (2:ℕ)^4=16 by decide];omega
    rw [hit,pow_add];ring

#print axioms wall_tail

end FiveSeedForest
