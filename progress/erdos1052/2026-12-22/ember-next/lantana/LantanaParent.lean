import LantanaGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lantana_parent (legal : Ivy (d-1)) (dp : 0<d) (sum : d+D=2^j)
    (room : a<j) (start : 1≤b) (stop : b≤a)
    (lo : 2^b*2^a+2^a≤2^b*D)
    (hi : 2^b*D<2^b*2^a+2*2^a) : b%4=1 := by
  have eq : 2^b*2^(a-b)=2^a := by rw [←pow_add,Nat.add_sub_of_le stop]
  have pos : 0<2^b := by positivity
  have l : 2^a+2^(a-b)≤D := by
    apply le_of_mul_le_mul_left _ pos
    rwa [mul_add,eq]
  have h : D<2^a+2*2^(a-b) := by
    apply lt_of_mul_lt_mul_left _ pos.le
    rwa [mul_add,mul_left_comm (2^b) 2,eq]
  have := lantana_gap (v:=1) legal dp sum room le_rfl start stop (by simp;omega) (by simp;omega)
  omega

theorem lantana_interval (legal : Ivy (d-1)) (dp : 0<d) (sum : d+D=2^j)
    (room : a<j) (large : 4≤a) :
    16*D<17*2^a ∨ 3*2^a≤2*D := by
  by_contra! no
  have rule := fun b => lantana_parent (b:=b) legal dp sum room
  have h₂ := rule 2 (by decide) (by omega)
  have h₃ := rule 3 (by decide) (by omega)
  have h₄ := rule 4 (by decide) (by omega)
  omega

#print axioms lantana_parent
#print axioms lantana_interval

end FiveSeedForest
