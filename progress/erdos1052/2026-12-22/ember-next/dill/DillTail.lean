import DillLast

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem dill_room (room : b*2^(4*(n+1))∣2^j) :
    2*b*2^(4*n)∣2^j ∧ 16*b*2^(4*n)∣2^j := by
  rw [show b*2^(4*(n+1))=16*b*2^(4*n) by rw [mul_add,mul_one,pow_add];ring] at room
  exact ⟨dvd_trans (mul_dvd_mul_right (mul_dvd_mul_right (by decide : 2∣16) b) _) room, room⟩

theorem dill_mod (main : A*d^2+C ≡ d*q [MOD 2^j])
    (eq : d ≡ a [MOD b]) (room : b∣2^j) :
    A*a^2+C ≡ a*q [MOD b] :=
  (((eq.symm.pow 2).mul_left A).add_right C).trans
    ((main.of_dvd room).trans (eq.mul_right q))

theorem dill_tail (main : A*d^2+C ≡ d*q [MOD 2^j])
    (ok : dillTail A C q k a b=true) (room : b*2^(4*k)∣2^j)
    (legal : Ivy z) (eq : d=a+b*z) : False := by
  induction k generalizing a b z with
  | zero => simp [dillTail] at ok
  | succ k ih =>
    have mod : d ≡ a [MOD b] := by
      rw [eq,add_comm]
      exact Nat.add_modEq_right_iff.mpr (dvd_mul_right _ _)
    have matchq := dill_mod main mod (dvd_trans (dvd_mul_right _ _) room)
    unfold Nat.ModEq at matchq
    simp only [dillTail,matchq,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at ok
    rcases yucca_split legal with ⟨t,rfl,hit⟩|⟨t,rfl,hit⟩
    · exact ih ok.1 (dill_room room).1 hit (by rw [eq];ring)
    exact ih ok.2 (dill_room room).2 hit (by rw [eq];ring)

#print axioms dill_room
#print axioms dill_mod
#print axioms dill_tail

end FiveSeedForest
