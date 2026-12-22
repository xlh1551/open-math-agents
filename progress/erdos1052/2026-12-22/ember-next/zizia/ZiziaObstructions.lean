import ZiziaCarry

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W J K Q S Z : ℕ}

theorem zizia_first (jp : 0<J) (jt : J≤G) (mx : x%15=0) (my : y%15=0)
    (hx : x/G%240 ∈ oxalList) (hy : y/G%240 ∈ oxalList)
    (r : x+y+J+G*K ≡ G [MOD G*16])
    (rows : (G%15=2 ∧ J%15=5 ∧ (K%16=0 ∨ K%16=2)) ∨
      (G%15=8 ∧ J%15=2 ∧ (K%16=0 ∨ K%16=8))) : False := by
  obtain ⟨b,a,ap,atop,eq,rm,rn⟩ := zizia_reduce (K:=K) (c:=1) jp jt mx my (by rwa [mul_one])
  apply zizia_pair hx hy ap atop eq
  rw [Nat.ModEq,Nat.mul_mod] at rm
  rw [Nat.ModEq] at rn
  rcases rows with ⟨gm,jm,km⟩|⟨gm,jm,km⟩
  · rw [gm,jm] at rm;left;omega
  rw [gm,jm] at rm;right;left;omega

theorem zizia_final (jp : 0<J) (jt : J≤G) (mx : x%15=0) (my : y%15=0)
    (hx : x/G%240 ∈ oxalList) (hy : y/G%240 ∈ oxalList)
    (r : x+y+J ≡ G*4 [MOD G*16])
    (gm : G%15=8) (jm : J%15=1) : False := by
  obtain ⟨b,a,ap,atop,eq,rm,rn⟩ := zizia_reduce (K:=0) (c:=4) jp jt mx my
    (by rwa [mul_zero,add_zero])
  apply zizia_pair hx hy ap atop eq
  rw [Nat.ModEq,Nat.mul_mod,gm,jm] at rm
  rw [Nat.ModEq] at rn
  right;right;omega

#print axioms zizia_first
#print axioms zizia_final

end FiveSeedForest
