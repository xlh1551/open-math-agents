import HalesiaTree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 48000000

theorem hls_h13_32 : hlsTree 13 32 5 32=false :=
  by decide +kernel

theorem hls_h13_33 : hlsTree 13 32 5 33=false :=
  by decide +kernel

theorem hls_h13_16 : hlsTree 13 33 4 16=false :=
  hls_split (k:=4) (p:=16) (s:=32) (by decide) (by decide) hls_h13_32 hls_h13_33

theorem hls_h13_17 : hlsTree 13 33 4 17=false :=
  by decide +kernel

theorem hls_h13_8 : hlsTree 13 34 3 8=false :=
  hls_split (k:=3) (p:=8) (s:=33) (by decide) (by decide) hls_h13_16 hls_h13_17

theorem hls_h13_9 : hlsTree 13 34 3 9=false :=
  by decide +kernel

theorem hls_h13_4 : hlsTree 13 35 2 4=false :=
  hls_split (k:=2) (p:=4) (s:=34) (by decide) (by decide) hls_h13_8 hls_h13_9

theorem hls_h13_5 : hlsTree 13 35 2 5=false :=
  by decide +kernel

theorem hls_h13_96 : hlsTree 13 31 6 96=false :=
  by decide +kernel

theorem hls_h13_97 : hlsTree 13 31 6 97=false :=
  by decide +kernel

theorem hls_h13_48 : hlsTree 13 32 5 48=false :=
  hls_split (k:=5) (p:=48) (s:=31) (by decide) (by decide) hls_h13_96 hls_h13_97

theorem hls_h13_49 : hlsTree 13 32 5 49=false :=
  by decide +kernel

theorem hls_h13_24 : hlsTree 13 33 4 24=false :=
  hls_split (k:=4) (p:=24) (s:=32) (by decide) (by decide) hls_h13_48 hls_h13_49

theorem hls_h13_25 : hlsTree 13 33 4 25=false :=
  by decide +kernel

theorem hls_h13_12 : hlsTree 13 34 3 12=false :=
  hls_split (k:=3) (p:=12) (s:=33) (by decide) (by decide) hls_h13_24 hls_h13_25

theorem hls_h13_13 : hlsTree 13 34 3 13=false :=
  by decide +kernel

theorem hls_h13_6 : hlsTree 13 35 2 6=false :=
  hls_split (k:=2) (p:=6) (s:=34) (by decide) (by decide) hls_h13_12 hls_h13_13

theorem hls_h13_224 : hlsTree 13 30 7 224=false :=
  by decide +kernel

theorem hls_h13_450 : hlsTree 13 29 8 450=false :=
  by decide +kernel

theorem hls_h13_451 : hlsTree 13 29 8 451=false :=
  by decide +kernel

theorem hls_h13_225 : hlsTree 13 30 7 225=false :=
  hls_split (k:=7) (p:=225) (s:=29) (by decide) (by decide) hls_h13_450 hls_h13_451

theorem hls_h13_112 : hlsTree 13 31 6 112=false :=
  hls_split (k:=6) (p:=112) (s:=30) (by decide) (by decide) hls_h13_224 hls_h13_225

theorem hls_h13_113 : hlsTree 13 31 6 113=false :=
  by decide +kernel

theorem hls_h13_56 : hlsTree 13 32 5 56=false :=
  hls_split (k:=5) (p:=56) (s:=31) (by decide) (by decide) hls_h13_112 hls_h13_113

theorem hls_h13_57 : hlsTree 13 32 5 57=false :=
  by decide +kernel

theorem hls_h13_28 : hlsTree 13 33 4 28=false :=
  hls_split (k:=4) (p:=28) (s:=32) (by decide) (by decide) hls_h13_56 hls_h13_57

theorem hls_h13_29 : hlsTree 13 33 4 29=false :=
  by decide +kernel

theorem hls_h13_14 : hlsTree 13 34 3 14=false :=
  hls_split (k:=3) (p:=14) (s:=33) (by decide) (by decide) hls_h13_28 hls_h13_29

theorem hls_h13_480 : hlsTree 13 29 8 480=false :=
  by decide +kernel

theorem hls_h13_962 : hlsTree 13 28 9 962=false :=
  by decide +kernel

theorem hls_h13_963 : hlsTree 13 28 9 963=false :=
  by decide +kernel

theorem hls_h13_481 : hlsTree 13 29 8 481=false :=
  hls_split (k:=8) (p:=481) (s:=28) (by decide) (by decide) hls_h13_962 hls_h13_963

theorem hls_h13_240 : hlsTree 13 30 7 240=false :=
  hls_split (k:=7) (p:=240) (s:=29) (by decide) (by decide) hls_h13_480 hls_h13_481

theorem hls_h13_241 : hlsTree 13 30 7 241=false :=
  by decide +kernel

theorem hls_h13_120 : hlsTree 13 31 6 120=false :=
  hls_split (k:=6) (p:=120) (s:=30) (by decide) (by decide) hls_h13_240 hls_h13_241

theorem hls_h13_121 : hlsTree 13 31 6 121=false :=
  by decide +kernel

theorem hls_h13_60 : hlsTree 13 32 5 60=false :=
  hls_split (k:=5) (p:=60) (s:=31) (by decide) (by decide) hls_h13_120 hls_h13_121

theorem hls_h13_61 : hlsTree 13 32 5 61=false :=
  by decide +kernel

theorem hls_h13_30 : hlsTree 13 33 4 30=false :=
  hls_split (k:=4) (p:=30) (s:=32) (by decide) (by decide) hls_h13_60 hls_h13_61

theorem hls_h13_992 : hlsTree 13 28 9 992=false :=
  by decide +kernel

theorem hls_h13_993 : hlsTree 13 28 9 993=false :=
  by decide +kernel

theorem hls_h13_496 : hlsTree 13 29 8 496=false :=
  hls_split (k:=8) (p:=496) (s:=28) (by decide) (by decide) hls_h13_992 hls_h13_993

theorem hls_h13_497 : hlsTree 13 29 8 497=false :=
  by decide +kernel

theorem hls_h13_248 : hlsTree 13 30 7 248=false :=
  hls_split (k:=7) (p:=248) (s:=29) (by decide) (by decide) hls_h13_496 hls_h13_497

theorem hls_h13_249 : hlsTree 13 30 7 249=false :=
  by decide +kernel

theorem hls_h13_124 : hlsTree 13 31 6 124=false :=
  hls_split (k:=6) (p:=124) (s:=30) (by decide) (by decide) hls_h13_248 hls_h13_249

theorem hls_h13_125 : hlsTree 13 31 6 125=false :=
  by decide +kernel

theorem hls_h13_62 : hlsTree 13 32 5 62=false :=
  hls_split (k:=5) (p:=62) (s:=31) (by decide) (by decide) hls_h13_124 hls_h13_125

theorem hls_h13_63 : hlsTree 13 32 5 63=false :=
  by decide +kernel

theorem hls_h13_31 : hlsTree 13 33 4 31=false :=
  hls_split (k:=4) (p:=31) (s:=32) (by decide) (by decide) hls_h13_62 hls_h13_63

theorem hls_h13_15 : hlsTree 13 34 3 15=false :=
  hls_split (k:=3) (p:=15) (s:=33) (by decide) (by decide) hls_h13_30 hls_h13_31

theorem hls_h13_7 : hlsTree 13 35 2 7=false :=
  hls_split (k:=2) (p:=7) (s:=34) (by decide) (by decide) hls_h13_14 hls_h13_15

theorem hls_search_13 : hlsAll 13=true :=
  hls_all hls_h13_4 hls_h13_5 hls_h13_6 hls_h13_7

#print axioms hls_h13_32
#print axioms hls_h13_33
#print axioms hls_h13_16
#print axioms hls_h13_17
#print axioms hls_h13_8
#print axioms hls_h13_9
#print axioms hls_h13_4
#print axioms hls_h13_5
#print axioms hls_h13_96
#print axioms hls_h13_97
#print axioms hls_h13_48
#print axioms hls_h13_49
#print axioms hls_h13_24
#print axioms hls_h13_25
#print axioms hls_h13_12
#print axioms hls_h13_13
#print axioms hls_h13_6
#print axioms hls_h13_224
#print axioms hls_h13_450
#print axioms hls_h13_451
#print axioms hls_h13_225
#print axioms hls_h13_112
#print axioms hls_h13_113
#print axioms hls_h13_56
#print axioms hls_h13_57
#print axioms hls_h13_28
#print axioms hls_h13_29
#print axioms hls_h13_14
#print axioms hls_h13_480
#print axioms hls_h13_962
#print axioms hls_h13_963
#print axioms hls_h13_481
#print axioms hls_h13_240
#print axioms hls_h13_241
#print axioms hls_h13_120
#print axioms hls_h13_121
#print axioms hls_h13_60
#print axioms hls_h13_61
#print axioms hls_h13_30
#print axioms hls_h13_992
#print axioms hls_h13_993
#print axioms hls_h13_496
#print axioms hls_h13_497
#print axioms hls_h13_248
#print axioms hls_h13_249
#print axioms hls_h13_124
#print axioms hls_h13_125
#print axioms hls_h13_62
#print axioms hls_h13_63
#print axioms hls_h13_31
#print axioms hls_h13_15
#print axioms hls_h13_7
#print axioms hls_search_13

end FiveSeedForest
