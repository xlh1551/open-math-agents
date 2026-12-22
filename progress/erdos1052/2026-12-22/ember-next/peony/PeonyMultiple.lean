import PeonyPolynomial

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem peony_weighted {Z : ℤ} (H : PeonyLower e d a h u q)
    (hit : Int.ModEq ((2^h:ℕ):ℤ) (d:ℤ) Z)
    (size : Z.natAbs<2^s) (cost : s+L=a) (two : 2≤s) (many : 2*h≤L) :
    L+3*h<e+7 := by
  have low := peony_lift H hit size (by omega) two
  have bound : 3*h<a+u+6+(s+1) := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    calc
      2^(3*h)=2^h*2^(2*h) := by rw [←pow_add];congr 1;omega
      _ < 2*q*2^s*2^(2*h) := Nat.mul_lt_mul_of_pos_right low (by positivity)
      _ = q*2^(2*h)*2^(s+1) := by rw [pow_succ];ring
      _ < 2^(a+u+6)*2^(s+1) := Nat.mul_lt_mul_of_pos_right H.limit (by positivity)
      _ = 2^(a+u+6+(s+1)) := (pow_add _ _ _).symm
  have := H.split
  omega

theorem peony_multiple (F : NettleForest) (mm : m∈F.nodes)
    (least : ∀p∈F.nodes,m≤p) (dvd : F.value∣2^e+1) (narrow : 2*F.width≤e)
    (pm : p∈F.leaves) (ne : p≠m) :
    F.leafSum+3*F.cost m<e+7 ∧ 5*F.cost m<e+7 := by
  obtain ⟨many,s,two,cost,Z,hit,size⟩ := peony_leaves F mm least pm ne
  obtain ⟨u,split⟩ := Nat.exists_eq_add_of_le narrow
  obtain ⟨q,H⟩ := peony_lower F mm least dvd split
  have bound := peony_weighted H hit size cost two many
  exact ⟨bound,by omega⟩

#print axioms peony_weighted
#print axioms peony_multiple

end FiveSeedForest
