import SalviaAvoid

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {ξ : ℤ} {J : ℕ}

theorem salvia_carry (odd : Odd D) (left : Primrose D d J ξ i x)
    (right : Primrose D d J ξ (i+l) y) :
    ∃ ε≤1, ((2^l-1)*y)%D+y=x+D*ε := by
  have step : x ≡ 2^l*y [MOD D] := primrose_shift odd left right
  have dp := odd.pos
  have xp := left.bound
  have yp := right.bound
  let δ := ((2^l-1)*y)%D
  have small : δ<D := Nat.mod_lt _ dp
  have eq : (δ+y)%D=x := by
    have md := (Nat.mod_modEq ((2^l-1)*y) D).add_right y
    rw [show (2^l-1)*y+y=2^l*y by
      rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]] at md
    exact (show (δ+y)%D=x%D from md.trans step.symm).trans (Nat.mod_eq_of_lt xp)
  by_cases lt : δ+y<D
  · rw [Nat.mod_eq_of_lt lt] at eq
    exact ⟨0,by decide,by rw [mul_zero,add_zero];exact eq⟩
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at eq
  exact ⟨1,by decide,by change δ+y=x+D*1;omega⟩

theorem salvia_difference (legal : Ivy (d-1)) (odd : Odd D)
    (left : Primrose D d J ξ i x) (right : Primrose D d J ξ (i+l) y)
    (room : i+l+v+12≤J) :
    ∃ W : ℕ, D*W+((2^l-1)*y)%D ≡ 0 [MOD 2^(v+12)] ∧ W/2^v%4096≠2634 := by
  let M : ℕ := 2^(v+12)
  let Z := (d-1)/2^i
  let Y := (d-1)/2^(i+l)
  obtain ⟨ε,small,eq⟩ := salvia_carry odd left right
  let W := Z+M*(Y+ε)-(Y+ε)
  have sub : W+Y+ε ≡ Z [MOD M] := by
    have le : Y+ε≤M*(Y+ε) := Nat.le_mul_of_pos_left _ (by unfold M;positivity)
    unfold W
    rw [add_assoc,Nat.sub_add_cancel (le.trans (Nat.le_add_left _ Z))]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  refine ⟨W,?_,salvia_avoid legal small sub⟩
  have hx : D*Z+x ≡ 0 [MOD M] := left.bits.of_dvd (pow_dvd_pow _ (by omega))
  have hy : D*Y+y ≡ 0 [MOD M] := right.bits.of_dvd (pow_dvd_pow _ (by omega))
  apply Nat.ModEq.add_right_cancel' (D*Y+y)
  rw [zero_add,show D*W+((2^l-1)*y)%D+(D*Y+y)=D*(W+Y+ε)+x by
    rw [mul_add,mul_add];omega]
  exact ((sub.mul_left D).add_right x).trans (hx.trans hy.symm)

#print axioms salvia_carry
#print axioms salvia_difference

end FiveSeedForest
