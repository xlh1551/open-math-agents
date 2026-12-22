import EndiveCheck

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem endive_table (hi : endiveHigh p=true) (lo : endiveLow w t n=true)
    (low : 256≤p) (high : p<512) (left : p^2<1024*(n+1)) (right : 1024*n<(p+1)^2)
    (size : t≤9) (odd : w=1 ∨ w=3) : endiveKeep w t n=true := by
  have check := endive_check
  rw [endiveCheck,List.all_eq_true] at check
  have row := check (p-256) (List.mem_range.mpr (by omega))
  dsimp only at row
  rw [show 256+(p-256)=p by omega,hi] at row
  simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true] at row
  have add : (p+1)^2=p^2+2*p+1 := by ring
  have test : endiveTest p n=true := by
    rcases (show n=p^2/1024 ∨ n=p^2/1024+1 by omega) with rfl|rfl
    · exact row.1
    exact row.2
  simp only [endiveTest,decide_eq_false (Nat.not_le.mpr right),Bool.false_or,
    List.all_eq_true] at test
  have hit := test t (List.mem_range.mpr (by omega)) w (by simpa using odd)
  simpa only [lo,Bool.not_true,Bool.false_or] using hit

theorem endive_diff (eq : z+v ≡ u [MOD 15]) : endiveDiff u v=z%15 := by
  unfold Nat.ModEq at eq
  unfold endiveDiff
  omega

theorem endive_digit (legal : Ivy z) (i : ℕ) : endiveDigit (z/2^i%15)=true := by
  simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq]
  have := nerine_prefix legal i
  tauto

#print axioms endive_table
#print axioms endive_diff
#print axioms endive_digit

end FiveSeedForest
