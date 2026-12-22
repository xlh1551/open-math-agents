import TulipIsolate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tulip_parity (H : Sweetpea e d j h u g m q)
    (T : Tamarisk d j u q w A n X v L Y) (S : TulipScale u g m p n v l a b c 1)
    (ot : Odd t) (lt : t<2^c) (md : 2^(3*l)*t ≡ 2^u [MOD 15]) : 6≤c := by
  have ou := Nat.odd_iff.mp H.odd
  have phase := tamarisk_phase H T
  have split := H.lower.split
  have grade := H.grade
  have sc := H.scale
  have time := T.time
  have ms := S.ms
  have vs := S.vs
  have cal : (3*l)%4=0 ∨ (3*l)%4=2 := by omega
  have ua : u%4=1 ∨ u%4=3 := by omega
  have ev : c%2=0 := by omega
  have tmin : 17≤t := by
    have parity := Nat.odd_iff.mp ot
    unfold Nat.ModEq at md
    rw [Nat.mul_mod,nerine_cycle (3*l),nerine_cycle u] at md
    rcases cal with x|x <;> rcases ua with y|y <;>
      rw [x,y] at md <;> norm_num at md <;> omega
  by_contra! sm
  have bd := Nat.pow_le_pow_right (by decide : 0<2) (show c≤4 by omega)
  norm_num at bd
  omega

#print axioms tulip_parity

end FiveSeedForest
