import EndiveLiftCheck

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem endive_lift (legal : Ivy (d-1)) (v : Y=(d-1)/2^u)
    (hit : (Y+yuccaQ 32768 a)%32768=N%32768)
    (row : endiveLift a N r=true) : Y%15≠r := by
  intro re
  have cap : yuccaQ 32768 a<32768 := Nat.mod_lt _ (by decide)
  let b := Y%491520/32768
  have small : b<15 := by unfold b;omega
  rw [endiveLift] at row
  dsimp only at row
  rw [List.all_eq_true] at row
  have test := row b (List.mem_range.mpr small)
  have eq : (N+32768-yuccaQ 32768 a)%32768+32768*b=Y%491520 := by
    unfold b
    omega
  rw [eq,show Y%491520%15=r by omega] at test
  simp only [bne_self_eq_false,Bool.false_or,List.any_eq_true,Bool.not_eq_true'] at test
  obtain ⟨i,hi,miss⟩ := test
  have lt := List.mem_range.mp hi
  have dig := endive_digit legal (u+i)
  rw [pow_add,←Nat.div_div_eq_div_mul,←v] at dig
  have eqi : Y%491520/2^i%15=Y/2^i%15 := by
    interval_cases i <;> norm_num <;> omega
  rw [eqi,dig] at miss
  contradiction

theorem endive_rows (eight : d%8=1) (legal : Ivy (d-1)) :
    let a := d%32768
    a*yuccaQ 32768 a%32768=1 ∧ endiveLift a 8 3=true ∧
    endiveLift a 113 0=true ∧ endiveLift a 120 7=true ∧ endiveLift a 248 1=true := by
  intro a
  have bits := yucca_bits (ivy_base legal 15)
  rw [show (d-1)%2^15=a-1 by unfold a;omega] at bits
  have all := endive_lifts
  rw [endiveLifts,List.all_eq_true] at all
  have row := all (a/8) (List.mem_range.mpr (by unfold a;omega))
  dsimp only at row
  rw [show 1+8*(a/8)=a by unfold a;omega,bits] at row
  simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at row
  exact ⟨row.1.1.1.1,row.1.1.1.2,row.1.1.2,row.1.2,row.2⟩

#print axioms endive_lift
#print axioms endive_rows

end FiveSeedForest
