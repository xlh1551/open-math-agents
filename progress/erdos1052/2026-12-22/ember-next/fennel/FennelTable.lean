import FennelCheck

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fennel_table (hi : fennelHigh p=true) (top : endiveHigh (p/256)=true)
    (lo : fennelLow t n=true) (low : 65536≤p) (high : p<131072)
    (left : p^2<262144*(n+1)) (right : 262144*n<(p+1)^2)
    (size : 8≤t) (cap : t≤16) : n∈fennelAllowed t := by
  have check := fennel_check ((p/256-256)/16) (by omega)
  rw [fennelPage,List.all_eq_true] at check
  have block := check ((p/256-256)%16) (List.mem_range.mpr (by omega))
  dsimp only at block
  rw [show 256+16*((p/256-256)/16)+(p/256-256)%16=p/256 by omega,top] at block
  simp only [Bool.not_true,Bool.false_or,List.all_eq_true] at block
  have row := block (p%256) (List.mem_range.mpr (by omega))
  rw [show 256*(p/256)+p%256=p by omega,hi] at row
  simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true] at row
  have add : (p+1)^2=p^2+2*p+1 := by ring
  have test : fennelTest p n=true := by
    rcases (show n=p^2/262144 ∨ n=p^2/262144+1 by omega) with rfl|rfl
    · exact row.1
    exact row.2
  simp only [fennelTest,decide_eq_false (Nat.not_le.mpr right),Bool.false_or,
    List.all_eq_true] at test
  have hit := test (t-8) (List.mem_range.mpr (by omega))
  rw [show 8+(t-8)=t by omega,lo] at hit
  simpa only [Bool.not_true,Bool.false_or,decide_eq_true_eq] using hit

#print axioms fennel_table

end FiveSeedForest
