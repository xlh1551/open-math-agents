import AcrocliniumLog

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem acr_three (rp : 0 < r) (ou : u%2=1) (win :
    (2*j≤e ∧ 3*((u+1)/2)+11≤Nat.log 2 r) ∨ 3*u+11≤Nat.log 2 r ∨
    (e<2*j ∧ 7≤u ∧ 3*u+2≤Nat.log 2 r)) :
    ∃ c, AcrTest 3 1 0 r 1 (zphC e j u) u c := by
  have hp : 2≤2^((u+1)/2) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 1≤(u+1)/2 by omega)
  have hb : 2^((u+1)/2)≤2^u := Nat.pow_le_pow_right (by decide) (by omega)
  have cb : zphC e j u≤2^u := by unfold zphC;split <;> omega
  apply acr_window (P:=4) (Q:=4) (A:=11) (E:=11) rp (by decide) (by decide) (by decide)
  · change 3*max 1 (2^((u+1)/2)*1)+1*1*2^((u+1)/2)≤4*2^((u+1)/2)
    omega
  · change 3*max (zphC e j u*1) (2^((u+1)/2)*1)+1*1*2^((u+1)/2)≤4*2^u
    omega
  omega

theorem acr_five (rp : 0 < r) (ou : u%2=1) (win :
    (2*j≤e ∧ 5*((u+1)/2)+25≤Nat.log 2 r) ∨ 5*u+30≤Nat.log 2 r ∨
    (e<2*j ∧ 7≤u ∧ 5*u+15≤Nat.log 2 r)) :
    ∃ c, AcrTest 5 3 1 r 1 (zphC e j u) u c := by
  have hp : 2≤2^((u+1)/2) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 1≤(u+1)/2 by omega)
  have hb : 2^((u+1)/2)≤2^u := Nat.pow_le_pow_right (by decide) (by omega)
  have cb : zphC e j u≤2^u := by unfold zphC;split <;> omega
  apply acr_window (P:=11) (Q:=21) (A:=25) (E:=30) rp (by decide) (by decide) (by decide)
  · change 5*max 4 (2^((u+1)/2)*2)+1*1*2^((u+1)/2)≤11*2^((u+1)/2)
    omega
  · change 5*max (zphC e j u*4) (2^((u+1)/2)*2)+1*1*2^((u+1)/2)≤21*2^u
    omega
  omega

#print axioms acr_three
#print axioms acr_five

end FiveSeedForest
