import ZiziaTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W J K Q S Z : ℕ}

theorem zizia_carry (jp : 0<J) (jt : J≤G)
    (sum : x+y+J=G*b) :
    ∃ a : ℕ, 1≤a ∧ a≤2 ∧ b=x/G+y/G+a := by
  have gp : 0<G := jp.trans_le jt
  have eq : G*b=G*(x/G+y/G)+(x%G+y%G+J) := by
    rw [mul_add]
    have := Nat.div_add_mod x G
    have := Nat.div_add_mod y G
    omega
  have pos : x/G+y/G<b := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le G)
    omega
  have top : b<x/G+y/G+3 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le G)
    rw [mul_add G _ 3]
    have := Nat.mod_lt x gp
    have := Nat.mod_lt y gp
    omega
  exact ⟨b-(x/G+y/G),by omega,by omega,by omega⟩

theorem zizia_reduce (jp : 0<J) (jt : J≤G) (mx : x%15=0) (my : y%15=0)
    (r : x+y+J+G*K ≡ G*c [MOD G*16]) :
    ∃ b a : ℕ, 1≤a ∧ a≤2 ∧ b=x/G+y/G+a ∧ G*b ≡ J [MOD 15] ∧
      b+K ≡ c [MOD 16] := by
  have dv : G∣x+y+J :=
    (Nat.dvd_add_left (dvd_mul_right G K)).mp
      ((r.dvd_iff (dvd_mul_right G 16)).mpr (dvd_mul_right G c))
  obtain ⟨b,sum⟩ := dv
  obtain ⟨a,ap,atop,id⟩ := zizia_carry jp jt sum
  refine ⟨b,a,ap,atop,id,?_,?_⟩
  · rw [←sum,Nat.ModEq];omega
  rw [sum,←mul_add] at r
  exact Nat.ModEq.mul_left_cancel' (by omega) r

#print axioms zizia_carry
#print axioms zizia_reduce

end FiveSeedForest
