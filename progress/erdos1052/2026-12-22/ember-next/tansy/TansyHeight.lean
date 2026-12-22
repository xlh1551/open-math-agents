import TansyBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tansy_upper_linear (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (prime : ∀p∈F.nodes,Nat.Prime p) (odd : Odd e) (dvd : F.value∣2^e+1)
    (low : 3≤p) (dv : p∣e) (hi : e<2*F.width) :
    e≤(10+4*Nat.log 2 p)*tansyLift p ∨
    16*tansyLift p*F.cost m+e≤(4*e+58)*tansyLift p := by
  rcases le_total (e+4-4*F.cost m+8) (Nat.log 2 p) with le|le
  · exact Or.inl (tansy_upper F mm least prime odd dvd low dv hi le_rfl le)
  right
  have b := tansy_upper F mm least prime odd dvd low dv hi le le_rfl
  have := fern_forest F mm least odd dvd
  have eq : 16*F.cost m+(10+4*(e+4-4*F.cost m+8))=4*e+58 := by omega
  rw [←eq,add_mul,mul_right_comm 16]
  omega

theorem tansy_upper_small (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (prime : ∀p∈F.nodes,Nat.Prime p) (odd : Odd e) (dvd : F.value∣2^e+1)
    (low : 3≤p) (dv : p∣e) (hi : e<2*F.width) (small : p<4096) :
    16*tansyLift p*F.cost m+e≤(4*e+58)*tansyLift p := by
  have lt : Nat.log 2 p<12 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_log_le_self 2 (show p≠0 by omega)).trans_lt small)
  have := fern_forest F mm least odd dvd
  have b := tansy_upper F mm least prime odd dvd low dv hi
    (show Nat.log 2 p≤e+4-4*F.cost m+8 by omega) le_rfl
  have eq : 16*F.cost m+(10+4*(e+4-4*F.cost m+8))=4*e+58 := by omega
  rw [←eq,add_mul,mul_right_comm 16]
  omega

#print axioms tansy_upper_linear
#print axioms tansy_upper_small

end FiveSeedForest
