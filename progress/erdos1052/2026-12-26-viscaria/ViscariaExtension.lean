import ViscariaExclusion

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem vsc_split (left : vscTree s w (2*c+1) (2*r)=false)
    (right : vscTree s w (2*c) (2*r+1)=false) : vscTree s (w+1) c r=false := by
  rw [vscTree]
  simp [left,right]

set_option maxHeartbeats 36000000

theorem vsc_middle : vscTree 28 21 0 0=false := by decide +kernel

theorem vsc_part_19_0 : vscTree 50 19 63 0=false := by decide +kernel

theorem vsc_part_19_1 : vscTree 50 19 62 1=false := by decide +kernel

theorem vsc_part_20_0 : vscTree 50 20 31 0=false :=
  vsc_split (s:=50) (w:=19) (c:=31) (r:=0) vsc_part_19_0 vsc_part_19_1

theorem vsc_part_19_2 : vscTree 50 19 61 2=false := by decide +kernel

theorem vsc_part_19_3 : vscTree 50 19 60 3=false := by decide +kernel

theorem vsc_part_20_1 : vscTree 50 20 30 1=false :=
  vsc_split (s:=50) (w:=19) (c:=30) (r:=1) vsc_part_19_2 vsc_part_19_3

theorem vsc_part_21_0 : vscTree 50 21 15 0=false :=
  vsc_split (s:=50) (w:=20) (c:=15) (r:=0) vsc_part_20_0 vsc_part_20_1

theorem vsc_part_21_1 : vscTree 50 21 14 1=false := by decide +kernel

theorem vsc_part_22_0 : vscTree 50 22 7 0=false :=
  vsc_split (s:=50) (w:=21) (c:=7) (r:=0) vsc_part_21_0 vsc_part_21_1

theorem vsc_part_22_1 : vscTree 50 22 6 1=false := by decide +kernel

theorem vsc_part_23_0 : vscTree 50 23 3 0=false :=
  vsc_split (s:=50) (w:=22) (c:=3) (r:=0) vsc_part_22_0 vsc_part_22_1

theorem vsc_part_23_1 : vscTree 50 23 2 1=false := by decide +kernel

theorem vsc_part_24_0 : vscTree 50 24 1 0=false :=
  vsc_split (s:=50) (w:=23) (c:=1) (r:=0) vsc_part_23_0 vsc_part_23_1

theorem vsc_part_19_32 : vscTree 50 19 31 32=false := by decide +kernel

theorem vsc_part_19_33 : vscTree 50 19 30 33=false := by decide +kernel

theorem vsc_part_20_16 : vscTree 50 20 15 16=false :=
  vsc_split (s:=50) (w:=19) (c:=15) (r:=16) vsc_part_19_32 vsc_part_19_33

theorem vsc_part_20_17 : vscTree 50 20 14 17=false := by decide +kernel

theorem vsc_part_21_8 : vscTree 50 21 7 8=false :=
  vsc_split (s:=50) (w:=20) (c:=7) (r:=8) vsc_part_20_16 vsc_part_20_17

theorem vsc_part_21_9 : vscTree 50 21 6 9=false := by decide +kernel

theorem vsc_part_22_4 : vscTree 50 22 3 4=false :=
  vsc_split (s:=50) (w:=21) (c:=3) (r:=4) vsc_part_21_8 vsc_part_21_9

theorem vsc_part_22_5 : vscTree 50 22 2 5=false := by decide +kernel

theorem vsc_part_23_2 : vscTree 50 23 1 2=false :=
  vsc_split (s:=50) (w:=22) (c:=1) (r:=2) vsc_part_22_4 vsc_part_22_5

theorem vsc_part_19_48 : vscTree 50 19 15 48=false := by decide +kernel

theorem vsc_part_19_49 : vscTree 50 19 14 49=false := by decide +kernel

theorem vsc_part_20_24 : vscTree 50 20 7 24=false :=
  vsc_split (s:=50) (w:=19) (c:=7) (r:=24) vsc_part_19_48 vsc_part_19_49

theorem vsc_part_20_25 : vscTree 50 20 6 25=false := by decide +kernel

theorem vsc_part_21_12 : vscTree 50 21 3 12=false :=
  vsc_split (s:=50) (w:=20) (c:=3) (r:=12) vsc_part_20_24 vsc_part_20_25

theorem vsc_part_21_13 : vscTree 50 21 2 13=false := by decide +kernel

theorem vsc_part_22_6 : vscTree 50 22 1 6=false :=
  vsc_split (s:=50) (w:=21) (c:=1) (r:=6) vsc_part_21_12 vsc_part_21_13

theorem vsc_part_19_56 : vscTree 50 19 7 56=false := by decide +kernel

theorem vsc_part_19_57 : vscTree 50 19 6 57=false := by decide +kernel

theorem vsc_part_20_28 : vscTree 50 20 3 28=false :=
  vsc_split (s:=50) (w:=19) (c:=3) (r:=28) vsc_part_19_56 vsc_part_19_57

theorem vsc_part_20_29 : vscTree 50 20 2 29=false := by decide +kernel

theorem vsc_part_21_14 : vscTree 50 21 1 14=false :=
  vsc_split (s:=50) (w:=20) (c:=1) (r:=14) vsc_part_20_28 vsc_part_20_29

theorem vsc_part_19_60 : vscTree 50 19 3 60=false := by decide +kernel

theorem vsc_part_19_61 : vscTree 50 19 2 61=false := by decide +kernel

theorem vsc_part_20_30 : vscTree 50 20 1 30=false :=
  vsc_split (s:=50) (w:=19) (c:=1) (r:=30) vsc_part_19_60 vsc_part_19_61

theorem vsc_part_19_62 : vscTree 50 19 1 62=false := by decide +kernel

theorem vsc_part_19_63 : vscTree 50 19 0 63=false := by decide +kernel

theorem vsc_part_20_31 : vscTree 50 20 0 31=false :=
  vsc_split (s:=50) (w:=19) (c:=0) (r:=31) vsc_part_19_62 vsc_part_19_63

theorem vsc_part_21_15 : vscTree 50 21 0 15=false :=
  vsc_split (s:=50) (w:=20) (c:=0) (r:=15) vsc_part_20_30 vsc_part_20_31

theorem vsc_part_22_7 : vscTree 50 22 0 7=false :=
  vsc_split (s:=50) (w:=21) (c:=0) (r:=7) vsc_part_21_14 vsc_part_21_15

theorem vsc_part_23_3 : vscTree 50 23 0 3=false :=
  vsc_split (s:=50) (w:=22) (c:=0) (r:=3) vsc_part_22_6 vsc_part_22_7

theorem vsc_part_24_1 : vscTree 50 24 0 1=false :=
  vsc_split (s:=50) (w:=23) (c:=0) (r:=1) vsc_part_23_2 vsc_part_23_3

theorem vsc_further : vscTree 50 25 0 0=false :=
  vsc_split (s:=50) (w:=24) (c:=0) (r:=0) vsc_part_24_0 vsc_part_24_1

#print axioms vsc_split
#print axioms vsc_middle
#print axioms vsc_part_19_0
#print axioms vsc_part_19_1
#print axioms vsc_part_20_0
#print axioms vsc_part_19_2
#print axioms vsc_part_19_3
#print axioms vsc_part_20_1
#print axioms vsc_part_21_0
#print axioms vsc_part_21_1
#print axioms vsc_part_22_0
#print axioms vsc_part_22_1
#print axioms vsc_part_23_0
#print axioms vsc_part_23_1
#print axioms vsc_part_24_0
#print axioms vsc_part_19_32
#print axioms vsc_part_19_33
#print axioms vsc_part_20_16
#print axioms vsc_part_20_17
#print axioms vsc_part_21_8
#print axioms vsc_part_21_9
#print axioms vsc_part_22_4
#print axioms vsc_part_22_5
#print axioms vsc_part_23_2
#print axioms vsc_part_19_48
#print axioms vsc_part_19_49
#print axioms vsc_part_20_24
#print axioms vsc_part_20_25
#print axioms vsc_part_21_12
#print axioms vsc_part_21_13
#print axioms vsc_part_22_6
#print axioms vsc_part_19_56
#print axioms vsc_part_19_57
#print axioms vsc_part_20_28
#print axioms vsc_part_20_29
#print axioms vsc_part_21_14
#print axioms vsc_part_19_60
#print axioms vsc_part_19_61
#print axioms vsc_part_20_30
#print axioms vsc_part_19_62
#print axioms vsc_part_19_63
#print axioms vsc_part_20_31
#print axioms vsc_part_21_15
#print axioms vsc_part_22_7
#print axioms vsc_part_23_3
#print axioms vsc_part_24_1
#print axioms vsc_further

end FiveSeedForest
