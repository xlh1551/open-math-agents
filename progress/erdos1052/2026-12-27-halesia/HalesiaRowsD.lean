import HalesiaTree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 48000000

theorem hls_h29_512 : hlsTree 29 28 9 512=false :=
  by decide +kernel

theorem hls_h29_1026 : hlsTree 29 27 10 1026=false :=
  by decide +kernel

theorem hls_h29_1027 : hlsTree 29 27 10 1027=false :=
  by decide +kernel

theorem hls_h29_513 : hlsTree 29 28 9 513=false :=
  hls_split (k:=9) (p:=513) (s:=27) (by decide) (by decide) hls_h29_1026 hls_h29_1027

theorem hls_h29_256 : hlsTree 29 29 8 256=false :=
  hls_split (k:=8) (p:=256) (s:=28) (by decide) (by decide) hls_h29_512 hls_h29_513

theorem hls_h29_257 : hlsTree 29 29 8 257=false :=
  by decide +kernel

theorem hls_h29_128 : hlsTree 29 30 7 128=false :=
  hls_split (k:=7) (p:=128) (s:=29) (by decide) (by decide) hls_h29_256 hls_h29_257

theorem hls_h29_129 : hlsTree 29 30 7 129=false :=
  by decide +kernel

theorem hls_h29_64 : hlsTree 29 31 6 64=false :=
  hls_split (k:=6) (p:=64) (s:=30) (by decide) (by decide) hls_h29_128 hls_h29_129

theorem hls_h29_65 : hlsTree 29 31 6 65=false :=
  by decide +kernel

theorem hls_h29_32 : hlsTree 29 32 5 32=false :=
  hls_split (k:=5) (p:=32) (s:=31) (by decide) (by decide) hls_h29_64 hls_h29_65

theorem hls_h29_33 : hlsTree 29 32 5 33=false :=
  by decide +kernel

theorem hls_h29_16 : hlsTree 29 33 4 16=false :=
  hls_split (k:=4) (p:=16) (s:=32) (by decide) (by decide) hls_h29_32 hls_h29_33

theorem hls_h29_17 : hlsTree 29 33 4 17=false :=
  by decide +kernel

theorem hls_h29_8 : hlsTree 29 34 3 8=false :=
  hls_split (k:=3) (p:=8) (s:=33) (by decide) (by decide) hls_h29_16 hls_h29_17

theorem hls_h29_9 : hlsTree 29 34 3 9=false :=
  by decide +kernel

theorem hls_h29_4 : hlsTree 29 35 2 4=false :=
  hls_split (k:=2) (p:=4) (s:=34) (by decide) (by decide) hls_h29_8 hls_h29_9

theorem hls_h29_5 : hlsTree 29 35 2 5=false :=
  by decide +kernel

theorem hls_h29_96 : hlsTree 29 31 6 96=false :=
  by decide +kernel

theorem hls_h29_194 : hlsTree 29 30 7 194=false :=
  by decide +kernel

theorem hls_h29_195 : hlsTree 29 30 7 195=false :=
  by decide +kernel

theorem hls_h29_97 : hlsTree 29 31 6 97=false :=
  hls_split (k:=6) (p:=97) (s:=30) (by decide) (by decide) hls_h29_194 hls_h29_195

theorem hls_h29_48 : hlsTree 29 32 5 48=false :=
  hls_split (k:=5) (p:=48) (s:=31) (by decide) (by decide) hls_h29_96 hls_h29_97

theorem hls_h29_49 : hlsTree 29 32 5 49=false :=
  by decide +kernel

theorem hls_h29_24 : hlsTree 29 33 4 24=false :=
  hls_split (k:=4) (p:=24) (s:=32) (by decide) (by decide) hls_h29_48 hls_h29_49

theorem hls_h29_25 : hlsTree 29 33 4 25=false :=
  by decide +kernel

theorem hls_h29_12 : hlsTree 29 34 3 12=false :=
  hls_split (k:=3) (p:=12) (s:=33) (by decide) (by decide) hls_h29_24 hls_h29_25

theorem hls_h29_13 : hlsTree 29 34 3 13=false :=
  by decide +kernel

theorem hls_h29_6 : hlsTree 29 35 2 6=false :=
  hls_split (k:=2) (p:=6) (s:=34) (by decide) (by decide) hls_h29_12 hls_h29_13

theorem hls_h29_7 : hlsTree 29 35 2 7=false :=
  by decide +kernel

theorem hls_search_29 : hlsAll 29=true :=
  hls_all hls_h29_4 hls_h29_5 hls_h29_6 hls_h29_7

theorem hls_h49_32 : hlsTree 49 32 5 32=false :=
  by decide +kernel

theorem hls_h49_66 : hlsTree 49 31 6 66=false :=
  by decide +kernel

theorem hls_h49_2144 : hlsTree 49 26 11 2144=false :=
  by decide +kernel

theorem hls_h49_2145 : hlsTree 49 26 11 2145=false :=
  by decide +kernel

theorem hls_h49_1072 : hlsTree 49 27 10 1072=false :=
  hls_split (k:=10) (p:=1072) (s:=26) (by decide) (by decide) hls_h49_2144 hls_h49_2145

theorem hls_h49_1073 : hlsTree 49 27 10 1073=false :=
  by decide +kernel

theorem hls_h49_536 : hlsTree 49 28 9 536=false :=
  hls_split (k:=9) (p:=536) (s:=27) (by decide) (by decide) hls_h49_1072 hls_h49_1073

theorem hls_h49_537 : hlsTree 49 28 9 537=false :=
  by decide +kernel

theorem hls_h49_268 : hlsTree 49 29 8 268=false :=
  hls_split (k:=8) (p:=268) (s:=28) (by decide) (by decide) hls_h49_536 hls_h49_537

theorem hls_h49_269 : hlsTree 49 29 8 269=false :=
  by decide +kernel

theorem hls_h49_134 : hlsTree 49 30 7 134=false :=
  hls_split (k:=7) (p:=134) (s:=29) (by decide) (by decide) hls_h49_268 hls_h49_269

theorem hls_h49_135 : hlsTree 49 30 7 135=false :=
  by decide +kernel

theorem hls_h49_67 : hlsTree 49 31 6 67=false :=
  hls_split (k:=6) (p:=67) (s:=30) (by decide) (by decide) hls_h49_134 hls_h49_135

theorem hls_h49_33 : hlsTree 49 32 5 33=false :=
  hls_split (k:=5) (p:=33) (s:=31) (by decide) (by decide) hls_h49_66 hls_h49_67

theorem hls_h49_16 : hlsTree 49 33 4 16=false :=
  hls_split (k:=4) (p:=16) (s:=32) (by decide) (by decide) hls_h49_32 hls_h49_33

theorem hls_h49_17 : hlsTree 49 33 4 17=false :=
  by decide +kernel

theorem hls_h49_8 : hlsTree 49 34 3 8=false :=
  hls_split (k:=3) (p:=8) (s:=33) (by decide) (by decide) hls_h49_16 hls_h49_17

theorem hls_h49_9 : hlsTree 49 34 3 9=false :=
  by decide +kernel

theorem hls_h49_4 : hlsTree 49 35 2 4=false :=
  hls_split (k:=2) (p:=4) (s:=34) (by decide) (by decide) hls_h49_8 hls_h49_9

theorem hls_h49_5 : hlsTree 49 35 2 5=false :=
  by decide +kernel

theorem hls_h49_96 : hlsTree 49 31 6 96=false :=
  by decide +kernel

theorem hls_h49_97 : hlsTree 49 31 6 97=false :=
  by decide +kernel

theorem hls_h49_48 : hlsTree 49 32 5 48=false :=
  hls_split (k:=5) (p:=48) (s:=31) (by decide) (by decide) hls_h49_96 hls_h49_97

theorem hls_h49_49 : hlsTree 49 32 5 49=false :=
  by decide +kernel

theorem hls_h49_24 : hlsTree 49 33 4 24=false :=
  hls_split (k:=4) (p:=24) (s:=32) (by decide) (by decide) hls_h49_48 hls_h49_49

theorem hls_h49_25 : hlsTree 49 33 4 25=false :=
  by decide +kernel

theorem hls_h49_12 : hlsTree 49 34 3 12=false :=
  hls_split (k:=3) (p:=12) (s:=33) (by decide) (by decide) hls_h49_24 hls_h49_25

theorem hls_h49_13 : hlsTree 49 34 3 13=false :=
  by decide +kernel

theorem hls_h49_6 : hlsTree 49 35 2 6=false :=
  hls_split (k:=2) (p:=6) (s:=34) (by decide) (by decide) hls_h49_12 hls_h49_13

theorem hls_h49_224 : hlsTree 49 30 7 224=false :=
  by decide +kernel

theorem hls_h49_225 : hlsTree 49 30 7 225=false :=
  by decide +kernel

theorem hls_h49_112 : hlsTree 49 31 6 112=false :=
  hls_split (k:=6) (p:=112) (s:=30) (by decide) (by decide) hls_h49_224 hls_h49_225

theorem hls_h49_113 : hlsTree 49 31 6 113=false :=
  by decide +kernel

theorem hls_h49_56 : hlsTree 49 32 5 56=false :=
  hls_split (k:=5) (p:=56) (s:=31) (by decide) (by decide) hls_h49_112 hls_h49_113

theorem hls_h49_57 : hlsTree 49 32 5 57=false :=
  by decide +kernel

theorem hls_h49_28 : hlsTree 49 33 4 28=false :=
  hls_split (k:=4) (p:=28) (s:=32) (by decide) (by decide) hls_h49_56 hls_h49_57

theorem hls_h49_29 : hlsTree 49 33 4 29=false :=
  by decide +kernel

theorem hls_h49_14 : hlsTree 49 34 3 14=false :=
  hls_split (k:=3) (p:=14) (s:=33) (by decide) (by decide) hls_h49_28 hls_h49_29

theorem hls_h49_15 : hlsTree 49 34 3 15=false :=
  by decide +kernel

theorem hls_h49_7 : hlsTree 49 35 2 7=false :=
  hls_split (k:=2) (p:=7) (s:=34) (by decide) (by decide) hls_h49_14 hls_h49_15

theorem hls_search_49 : hlsAll 49=true :=
  hls_all hls_h49_4 hls_h49_5 hls_h49_6 hls_h49_7

theorem hls_h53_32 : hlsTree 53 32 5 32=false :=
  by decide +kernel

theorem hls_h53_33 : hlsTree 53 32 5 33=false :=
  by decide +kernel

theorem hls_h53_16 : hlsTree 53 33 4 16=false :=
  hls_split (k:=4) (p:=16) (s:=32) (by decide) (by decide) hls_h53_32 hls_h53_33

theorem hls_h53_17 : hlsTree 53 33 4 17=false :=
  by decide +kernel

theorem hls_h53_8 : hlsTree 53 34 3 8=false :=
  hls_split (k:=3) (p:=8) (s:=33) (by decide) (by decide) hls_h53_16 hls_h53_17

theorem hls_h53_9 : hlsTree 53 34 3 9=false :=
  by decide +kernel

theorem hls_h53_4 : hlsTree 53 35 2 4=false :=
  hls_split (k:=2) (p:=4) (s:=34) (by decide) (by decide) hls_h53_8 hls_h53_9

theorem hls_h53_5 : hlsTree 53 35 2 5=false :=
  by decide +kernel

theorem hls_h53_96 : hlsTree 53 31 6 96=false :=
  by decide +kernel

theorem hls_h53_194 : hlsTree 53 30 7 194=false :=
  by decide +kernel

theorem hls_h53_195 : hlsTree 53 30 7 195=false :=
  by decide +kernel

theorem hls_h53_97 : hlsTree 53 31 6 97=false :=
  hls_split (k:=6) (p:=97) (s:=30) (by decide) (by decide) hls_h53_194 hls_h53_195

theorem hls_h53_48 : hlsTree 53 32 5 48=false :=
  hls_split (k:=5) (p:=48) (s:=31) (by decide) (by decide) hls_h53_96 hls_h53_97

theorem hls_h53_49 : hlsTree 53 32 5 49=false :=
  by decide +kernel

theorem hls_h53_24 : hlsTree 53 33 4 24=false :=
  hls_split (k:=4) (p:=24) (s:=32) (by decide) (by decide) hls_h53_48 hls_h53_49

theorem hls_h53_25 : hlsTree 53 33 4 25=false :=
  by decide +kernel

theorem hls_h53_12 : hlsTree 53 34 3 12=false :=
  hls_split (k:=3) (p:=12) (s:=33) (by decide) (by decide) hls_h53_24 hls_h53_25

theorem hls_h53_13 : hlsTree 53 34 3 13=false :=
  by decide +kernel

theorem hls_h53_6 : hlsTree 53 35 2 6=false :=
  hls_split (k:=2) (p:=6) (s:=34) (by decide) (by decide) hls_h53_12 hls_h53_13

theorem hls_h53_14 : hlsTree 53 34 3 14=false :=
  by decide +kernel

theorem hls_h53_15 : hlsTree 53 34 3 15=false :=
  by decide +kernel

theorem hls_h53_7 : hlsTree 53 35 2 7=false :=
  hls_split (k:=2) (p:=7) (s:=34) (by decide) (by decide) hls_h53_14 hls_h53_15

theorem hls_search_53 : hlsAll 53=true :=
  hls_all hls_h53_4 hls_h53_5 hls_h53_6 hls_h53_7

#print axioms hls_h29_512
#print axioms hls_h29_1026
#print axioms hls_h29_1027
#print axioms hls_h29_513
#print axioms hls_h29_256
#print axioms hls_h29_257
#print axioms hls_h29_128
#print axioms hls_h29_129
#print axioms hls_h29_64
#print axioms hls_h29_65
#print axioms hls_h29_32
#print axioms hls_h29_33
#print axioms hls_h29_16
#print axioms hls_h29_17
#print axioms hls_h29_8
#print axioms hls_h29_9
#print axioms hls_h29_4
#print axioms hls_h29_5
#print axioms hls_h29_96
#print axioms hls_h29_194
#print axioms hls_h29_195
#print axioms hls_h29_97
#print axioms hls_h29_48
#print axioms hls_h29_49
#print axioms hls_h29_24
#print axioms hls_h29_25
#print axioms hls_h29_12
#print axioms hls_h29_13
#print axioms hls_h29_6
#print axioms hls_h29_7
#print axioms hls_search_29
#print axioms hls_h49_32
#print axioms hls_h49_66
#print axioms hls_h49_2144
#print axioms hls_h49_2145
#print axioms hls_h49_1072
#print axioms hls_h49_1073
#print axioms hls_h49_536
#print axioms hls_h49_537
#print axioms hls_h49_268
#print axioms hls_h49_269
#print axioms hls_h49_134
#print axioms hls_h49_135
#print axioms hls_h49_67
#print axioms hls_h49_33
#print axioms hls_h49_16
#print axioms hls_h49_17
#print axioms hls_h49_8
#print axioms hls_h49_9
#print axioms hls_h49_4
#print axioms hls_h49_5
#print axioms hls_h49_96
#print axioms hls_h49_97
#print axioms hls_h49_48
#print axioms hls_h49_49
#print axioms hls_h49_24
#print axioms hls_h49_25
#print axioms hls_h49_12
#print axioms hls_h49_13
#print axioms hls_h49_6
#print axioms hls_h49_224
#print axioms hls_h49_225
#print axioms hls_h49_112
#print axioms hls_h49_113
#print axioms hls_h49_56
#print axioms hls_h49_57
#print axioms hls_h49_28
#print axioms hls_h49_29
#print axioms hls_h49_14
#print axioms hls_h49_15
#print axioms hls_h49_7
#print axioms hls_search_49
#print axioms hls_h53_32
#print axioms hls_h53_33
#print axioms hls_h53_16
#print axioms hls_h53_17
#print axioms hls_h53_8
#print axioms hls_h53_9
#print axioms hls_h53_4
#print axioms hls_h53_5
#print axioms hls_h53_96
#print axioms hls_h53_194
#print axioms hls_h53_195
#print axioms hls_h53_97
#print axioms hls_h53_48
#print axioms hls_h53_49
#print axioms hls_h53_24
#print axioms hls_h53_25
#print axioms hls_h53_12
#print axioms hls_h53_13
#print axioms hls_h53_6
#print axioms hls_h53_14
#print axioms hls_h53_15
#print axioms hls_h53_7
#print axioms hls_search_53

end FiveSeedForest
