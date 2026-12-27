import YellowbellsComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def zygBeta (g p A B : ℕ) := g*((g*p*(A+8-B%8)+7)%8+1)

def ZygCheck (g p r u H V F Q : ℕ) : Prop :=
  ∀ z : ℕ, z<2 →
    let A := if z=0 then F else 0
    let B := if z=0 then V else V+F
    2^u*H^2*r≤4096*(zygBeta g p A B)^2*p ∧
    H*(1+2^u)+B≤H*Q+A+p*zygBeta g p B A

theorem zyg_beta_ge (g p A B : ℕ) : g≤zygBeta g p A B :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem zyg_beta_le (hg : g=1 ∨ g=15) (p A B : ℕ) : zygBeta g p A B≤120 := by
  unfold zygBeta
  rcases hg with rfl|rfl <;> omega

theorem zyg_easy (size : H*(1+2^u)+V+F≤H*Q)
    (fst : 2^u*H^2*r≤4096*(zygBeta g p F V)^2*p)
    (snd : 2^u*H^2*r≤4096*(zygBeta g p 0 (V+F))^2*p) :
    ZygCheck g p r u H V F Q := by
  intro z hz A B
  constructor
  · unfold A B
    split
    · exact fst
    exact snd
  unfold B
  split <;> omega

#print axioms zyg_beta_ge
#print axioms zyg_beta_le
#print axioms zyg_easy

end FiveSeedForest
