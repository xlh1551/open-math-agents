import WisteriopsisWalk

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 42000000

theorem wlw_case : wlwTable 29 60=false := by decide +kernel

theorem wlw_row_1_0 : wlwWalk 37 1 0 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_1_1 : wlwWalk 37 1 1 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_1_2 : wlwWalk 37 1 2 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_1_3 : wlwWalk 37 1 3 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_1_4 : wlwWalk 37 1 4 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_1_5 : wlwWalk 37 1 5 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_1_6 : wlwWalk 37 1 6 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_1_7 : wlwWalk 37 1 7 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_1_8 : wlwWalk 37 1 8 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_1_9 : wlwWalk 37 1 9 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_1_10 : wlwWalk 37 1 10 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_1_11 : wlwWalk 37 1 11 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_1_12 : wlwWalk 37 1 12 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_1_13 : wlwWalk 37 1 13 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_1_14 : wlwWalk 37 1 14 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_1_15 : wlwWalk 37 1 15 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_1_16 : wlwWalk 37 1 16 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_9_0 : wlwWalk 37 9 0 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_9_1 : wlwWalk 37 9 1 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_9_2 : wlwWalk 37 9 2 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_9_3 : wlwWalk 37 9 3 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_9_4 : wlwWalk 37 9 4 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_9_5 : wlwWalk 37 9 5 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_9_6 : wlwWalk 37 9 6 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_9_7 : wlwWalk 37 9 7 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_9_8 : wlwWalk 37 9 8 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_9_9 : wlwWalk 37 9 9 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_9_10 : wlwWalk 37 9 10 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_9_11 : wlwWalk 37 9 11 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_9_12 : wlwWalk 37 9 12 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_9_13 : wlwWalk 37 9 13 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_9_14 : wlwWalk 37 9 14 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_9_15 : wlwWalk 37 9 15 62 0 0 0 0=false := by decide +kernel

theorem wlw_row_9_16 : wlwWalk 37 9 16 62 0 0 0 0=false := by decide +kernel

theorem wlw_rows (G : ℕ → Bool)
    (h0 : G 0=false)
    (h1 : G 1=false)
    (h2 : G 2=false)
    (h3 : G 3=false)
    (h4 : G 4=false)
    (h5 : G 5=false)
    (h6 : G 6=false)
    (h7 : G 7=false)
    (h8 : G 8=false)
    (h9 : G 9=false)
    (h10 : G 10=false)
    (h11 : G 11=false)
    (h12 : G 12=false)
    (h13 : G 13=false)
    (h14 : G 14=false)
    (h15 : G 15=false)
    (h16 : G 16=false) :
    (List.range 17).any G=false := by
  rw [show List.range 17=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] by decide]
  simp only [List.any_cons,List.any_nil,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,Bool.or_self]

theorem wlw_family_1 : (List.range 17).any (fun j => wlwWalk 37 1 j 62 0 0 0 0)=false :=
  wlw_rows (fun j => wlwWalk 37 1 j 62 0 0 0 0)
    wlw_row_1_0
    wlw_row_1_1
    wlw_row_1_2
    wlw_row_1_3
    wlw_row_1_4
    wlw_row_1_5
    wlw_row_1_6
    wlw_row_1_7
    wlw_row_1_8
    wlw_row_1_9
    wlw_row_1_10
    wlw_row_1_11
    wlw_row_1_12
    wlw_row_1_13
    wlw_row_1_14
    wlw_row_1_15
    wlw_row_1_16

theorem wlw_family_9 : (List.range 17).any (fun j => wlwWalk 37 9 j 62 0 0 0 0)=false :=
  wlw_rows (fun j => wlwWalk 37 9 j 62 0 0 0 0)
    wlw_row_9_0
    wlw_row_9_1
    wlw_row_9_2
    wlw_row_9_3
    wlw_row_9_4
    wlw_row_9_5
    wlw_row_9_6
    wlw_row_9_7
    wlw_row_9_8
    wlw_row_9_9
    wlw_row_9_10
    wlw_row_9_11
    wlw_row_9_12
    wlw_row_9_13
    wlw_row_9_14
    wlw_row_9_15
    wlw_row_9_16

theorem wlw_full : wlwTable 37 62=false := by
  simp only [wlwTable,List.any_cons,List.any_nil,show wlwGroup 37=17 by decide,
    wlw_family_1,wlw_family_9,Bool.or_self]

#print axioms wlw_case
#print axioms wlw_row_1_0
#print axioms wlw_row_1_1
#print axioms wlw_row_1_2
#print axioms wlw_row_1_3
#print axioms wlw_row_1_4
#print axioms wlw_row_1_5
#print axioms wlw_row_1_6
#print axioms wlw_row_1_7
#print axioms wlw_row_1_8
#print axioms wlw_row_1_9
#print axioms wlw_row_1_10
#print axioms wlw_row_1_11
#print axioms wlw_row_1_12
#print axioms wlw_row_1_13
#print axioms wlw_row_1_14
#print axioms wlw_row_1_15
#print axioms wlw_row_1_16
#print axioms wlw_row_9_0
#print axioms wlw_row_9_1
#print axioms wlw_row_9_2
#print axioms wlw_row_9_3
#print axioms wlw_row_9_4
#print axioms wlw_row_9_5
#print axioms wlw_row_9_6
#print axioms wlw_row_9_7
#print axioms wlw_row_9_8
#print axioms wlw_row_9_9
#print axioms wlw_row_9_10
#print axioms wlw_row_9_11
#print axioms wlw_row_9_12
#print axioms wlw_row_9_13
#print axioms wlw_row_9_14
#print axioms wlw_row_9_15
#print axioms wlw_row_9_16
#print axioms wlw_rows
#print axioms wlw_family_1
#print axioms wlw_family_9
#print axioms wlw_full

end FiveSeedForest
