import IrisEnd

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem iris_forbidden (legal : Ivy (d-1)) (m : ℕ) : (d-1)/2^m%8≠2 := by
  have no : ∀a∈ivyWords 5, a%8≠2 := by decide +kernel
  have := no _ (ivy_words legal 5 m)
  omega

theorem iris_block (legal : Ivy (d-1)) (dp : 0<d) (fp : 0<F)
    (hit : d ≡ F+2*2^m [MOD 2^(m+3)]) : 2^m<F := by
  by_contra! small
  have ed : d-1 ≡ F-1+2*2^m [MOD 2^(m+3)] := by
    apply Nat.ModEq.add_left_cancel' 1
    rw [Nat.add_sub_of_le dp,←add_assoc,Nat.add_sub_of_le fp]
    exact hit
  unfold Nat.ModEq at ed
  rw [pow_add,Nat.mod_mul,Nat.mod_eq_of_lt (show F-1+2*2^m<2^m*2^3 by omega)] at ed
  have lt := Nat.mod_lt (d-1) (by positivity : 0<2^m)
  have no := iris_forbidden legal m
  change (d-1)/2^m%2^3≠2 at no
  rcases lt_or_gt_of_ne no with lo|hi
  · have bd := Nat.mul_le_mul_left (2^m) (show (d-1)/2^m%2^3≤1 by omega)
    rw [mul_one] at bd
    omega
  have bd := Nat.mul_le_mul_left (2^m) (show 3≤(d-1)/2^m%2^3 by omega)
  omega

theorem iris_mod_four (h : q*(t*l^2) ≡ 1 [MOD 4]) : q ≡ t [MOD 4] := by
  have tab : ∀a<4, ∀b<4, ∀c<4, a*(b*c^2)%4=1 → a=b := by decide +kernel
  have reduced : q*(t*l^2) ≡ q%4*(t%4*(l%4)^2) [MOD 4] := by
    exact (Nat.mod_modEq q 4).symm.mul
      ((Nat.mod_modEq t 4).symm.mul ((Nat.mod_modEq l 4).symm.pow 2))
  exact tab _ (Nat.mod_lt q (by decide)) _ (Nat.mod_lt t (by decide)) _
    (Nat.mod_lt l (by decide)) (reduced.symm.trans h)

#print axioms iris_forbidden
#print axioms iris_block
#print axioms iris_mod_four

end FiveSeedForest
