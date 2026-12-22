import FennelWords

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fennel_group0 : (fennelAllowed 8).all (fennelRow 57 8)=true := by decide +kernel

theorem fennel_group1 : (fennelAllowed 9).all (fennelRow 57 9)=true := by decide +kernel

theorem fennel_group2 : (fennelAllowed 10).all (fennelRow 57 10)=true := by decide +kernel

theorem fennel_group3 : (fennelAllowed 11).all (fennelRow 57 11)=true := by decide +kernel

theorem fennel_group4 : (fennelAllowed 12).all (fennelRow 57 12)=true := by decide +kernel

theorem fennel_group5 : (fennelAllowed 13).all (fennelRow 57 13)=true := by decide +kernel

theorem fennel_group6 : (fennelAllowed 14).all (fennelRow 57 14)=true := by decide +kernel

theorem fennel_group7 : (fennelAllowed 15).all (fennelRow 57 15)=true := by decide +kernel

theorem fennel_group8 : (fennelAllowed 16).all (fennelRow 57 16)=true := by decide +kernel

theorem fennel_large : fennelBlock 57=true := by
  rw [fennelBlock,List.all_eq_true]
  intro i hi
  have size : i<9 := List.mem_range.mp hi
  interval_cases i
  · exact fennel_group0
  · exact fennel_group1
  · exact fennel_group2
  · exact fennel_group3
  · exact fennel_group4
  · exact fennel_group5
  · exact fennel_group6
  · exact fennel_group7
  · exact fennel_group8

#print axioms fennel_group0
#print axioms fennel_group1
#print axioms fennel_group2
#print axioms fennel_group3
#print axioms fennel_group4
#print axioms fennel_group5
#print axioms fennel_group6
#print axioms fennel_group7
#print axioms fennel_group8
#print axioms fennel_large

end FiveSeedForest
