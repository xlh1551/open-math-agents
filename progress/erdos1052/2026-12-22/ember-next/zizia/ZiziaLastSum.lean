import ZiziaFirstCut

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W J K Q S Z : ℕ}

theorem zizia_last_sum (gp : G*4=U^3) (jp : J+U=1+2*U^2)
    (tval : t+1=U+2*U^2*b)
    (sr : S ≡ t+U*t^2 [MOD G*16]) (yr : Y+1+t ≡ 0 [MOD G*16]) :
    S+Y+J ≡ G*4 [MOD G*16] := by
  have id : U*t^2+2*U^2=G*4+U+G*16*(b*(U-1)+U^2*b^2) := by
    have pos : 0<U := by
      by_contra! nu
      rw [show U=0 by omega] at tval
      simp at tval
    have e : t=U-1+2*U^2*b := by omega
    have p : U=U-1+1 := by omega
    rw [e,show G*16=4*(G*4) by ring,gp]
    generalize U-1=a at *
    rw [p]
    ring
  have cut : S+Y+1 ≡ U*t^2 [MOD G*16] := by
    calc
      _ ≡ t+U*t^2+Y+1 [MOD G*16] := (sr.add_right _).add_right _
      _ = U*t^2+(Y+1+t) := by ring
      _ ≡ U*t^2+0 [MOD G*16] := yr.add_left _
      _ = _ := add_zero _
  apply Nat.ModEq.add_right_cancel' U
  rw [add_assoc (S+Y),jp,←add_assoc]
  refine (cut.add_right _).trans ?_
  rw [id]
  simp

#print axioms zizia_last_sum

end FiveSeedForest
