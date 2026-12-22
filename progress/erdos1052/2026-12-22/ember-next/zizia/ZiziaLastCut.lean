import ZiziaLastSum

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W J K Q S Z : ℕ}

theorem zizia_last_cut (vp : 4≤v) (vr : v%4=0)
    (val : U=2^(v-1)) (bg : G*4=U^3)
    (tval : t+1=U+2*U^2*b)
    (ms : S%15=0) (my : Y%15=0)
    (hs : S/G%240∈oxalList) (hy : Y/G%240∈oxalList)
    (sr : S ≡ t+U*t^2 [MOD G*16]) (yr : Y+1+t ≡ 0 [MOD G*16]) : False := by
  have up : 8≤U := by rw [val];exact Nat.pow_le_pow_right (by decide : 0<2) (show 3≤v-1 by omega)
  obtain ⟨J,jp⟩ := Nat.exists_eq_add_of_le (show U≤1+2*U^2 by nlinarith only [up])
  have je : J+U=1+2*U^2 := by omega
  have jl : 0<J := by nlinarith only [up,je]
  have jt : J≤G := by nlinarith only [je,up,bg,Nat.mul_le_mul_left (U^2) up]
  have um : U%15=8 := by rw [val,nerine_cycle,show (v-1)%4=3 by omega];rfl
  have sq : U^2%15=4 := by rw [sq,Nat.mul_mod,um]
  have cube : U^3%15=2 := by rw [pow_succ,Nat.mul_mod,sq,um]
  exact zizia_final jl jt ms my hs hy (zizia_last_sum bg je tval sr yr)
    (by omega) (by omega)

#print axioms zizia_last_cut

end FiveSeedForest
