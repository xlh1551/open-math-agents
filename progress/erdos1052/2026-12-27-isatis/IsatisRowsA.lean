import IsatisTree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 48000000

theorem ist_h13_32 : istTree 13 38 5 32=false :=
  by decide +kernel

theorem ist_h13_66 : istTree 13 37 6 66=false :=
  by decide +kernel

theorem ist_h13_2144 : istTree 13 32 11 2144=false :=
  by decide +kernel

theorem ist_h13_2145 : istTree 13 32 11 2145=false :=
  by decide +kernel

theorem ist_h13_1072 : istTree 13 33 10 1072=false :=
  ist_split (k:=10) (p:=1072) (s:=32) (by decide) (by decide +kernel) ist_h13_2144 ist_h13_2145

theorem ist_h13_1073 : istTree 13 33 10 1073=false :=
  by decide +kernel

theorem ist_h13_536 : istTree 13 34 9 536=false :=
  ist_split (k:=9) (p:=536) (s:=33) (by decide) (by decide +kernel) ist_h13_1072 ist_h13_1073

theorem ist_h13_537 : istTree 13 34 9 537=false :=
  by decide +kernel

theorem ist_h13_268 : istTree 13 35 8 268=false :=
  ist_split (k:=8) (p:=268) (s:=34) (by decide) (by decide +kernel) ist_h13_536 ist_h13_537

theorem ist_h13_269 : istTree 13 35 8 269=false :=
  by decide +kernel

theorem ist_h13_134 : istTree 13 36 7 134=false :=
  ist_split (k:=7) (p:=134) (s:=35) (by decide) (by decide +kernel) ist_h13_268 ist_h13_269

theorem ist_h13_135 : istTree 13 36 7 135=false :=
  by decide +kernel

theorem ist_h13_67 : istTree 13 37 6 67=false :=
  ist_split (k:=6) (p:=67) (s:=36) (by decide) (by decide +kernel) ist_h13_134 ist_h13_135

theorem ist_h13_33 : istTree 13 38 5 33=false :=
  ist_split (k:=5) (p:=33) (s:=37) (by decide) (by decide +kernel) ist_h13_66 ist_h13_67

theorem ist_h13_16 : istTree 13 39 4 16=false :=
  ist_split (k:=4) (p:=16) (s:=38) (by decide) (by decide +kernel) ist_h13_32 ist_h13_33

theorem ist_h13_17 : istTree 13 39 4 17=false :=
  by decide +kernel

theorem ist_h13_8 : istTree 13 40 3 8=false :=
  ist_split (k:=3) (p:=8) (s:=39) (by decide) (by decide +kernel) ist_h13_16 ist_h13_17

theorem ist_h13_9 : istTree 13 40 3 9=false :=
  by decide +kernel

theorem ist_h13_4 : istTree 13 41 2 4=false :=
  ist_split (k:=2) (p:=4) (s:=40) (by decide) (by decide +kernel) ist_h13_8 ist_h13_9

theorem ist_h13_5 : istTree 13 41 2 5=false :=
  by decide +kernel

theorem ist_h13_24576 : istTree 13 29 14 24576=false :=
  by decide +kernel

theorem ist_h13_24577 : istTree 13 29 14 24577=false :=
  by decide +kernel

theorem ist_h13_12288 : istTree 13 30 13 12288=false :=
  ist_split (k:=13) (p:=12288) (s:=29) (by decide) (by decide +kernel) ist_h13_24576 ist_h13_24577

theorem ist_h13_12289 : istTree 13 30 13 12289=false :=
  by decide +kernel

theorem ist_h13_6144 : istTree 13 31 12 6144=false :=
  ist_split (k:=12) (p:=6144) (s:=30) (by decide) (by decide +kernel) ist_h13_12288 ist_h13_12289

theorem ist_h13_6145 : istTree 13 31 12 6145=false :=
  by decide +kernel

theorem ist_h13_3072 : istTree 13 32 11 3072=false :=
  ist_split (k:=11) (p:=3072) (s:=31) (by decide) (by decide +kernel) ist_h13_6144 ist_h13_6145

theorem ist_h13_3073 : istTree 13 32 11 3073=false :=
  by decide +kernel

theorem ist_h13_1536 : istTree 13 33 10 1536=false :=
  ist_split (k:=10) (p:=1536) (s:=32) (by decide) (by decide +kernel) ist_h13_3072 ist_h13_3073

theorem ist_h13_1537 : istTree 13 33 10 1537=false :=
  by decide +kernel

theorem ist_h13_768 : istTree 13 34 9 768=false :=
  ist_split (k:=9) (p:=768) (s:=33) (by decide) (by decide +kernel) ist_h13_1536 ist_h13_1537

theorem ist_h13_769 : istTree 13 34 9 769=false :=
  by decide +kernel

theorem ist_h13_384 : istTree 13 35 8 384=false :=
  ist_split (k:=8) (p:=384) (s:=34) (by decide) (by decide +kernel) ist_h13_768 ist_h13_769

theorem ist_h13_385 : istTree 13 35 8 385=false :=
  by decide +kernel

theorem ist_h13_192 : istTree 13 36 7 192=false :=
  ist_split (k:=7) (p:=192) (s:=35) (by decide) (by decide +kernel) ist_h13_384 ist_h13_385

theorem ist_h13_193 : istTree 13 36 7 193=false :=
  by decide +kernel

theorem ist_h13_96 : istTree 13 37 6 96=false :=
  ist_split (k:=6) (p:=96) (s:=36) (by decide) (by decide +kernel) ist_h13_192 ist_h13_193

theorem ist_h13_194 : istTree 13 36 7 194=false :=
  by decide +kernel

theorem ist_h13_390 : istTree 13 35 8 390=false :=
  by decide +kernel

theorem ist_h13_391 : istTree 13 35 8 391=false :=
  by decide +kernel

theorem ist_h13_195 : istTree 13 36 7 195=false :=
  ist_split (k:=7) (p:=195) (s:=35) (by decide) (by decide +kernel) ist_h13_390 ist_h13_391

theorem ist_h13_97 : istTree 13 37 6 97=false :=
  ist_split (k:=6) (p:=97) (s:=36) (by decide) (by decide +kernel) ist_h13_194 ist_h13_195

theorem ist_h13_48 : istTree 13 38 5 48=false :=
  ist_split (k:=5) (p:=48) (s:=37) (by decide) (by decide +kernel) ist_h13_96 ist_h13_97

theorem ist_h13_49 : istTree 13 38 5 49=false :=
  by decide +kernel

theorem ist_h13_24 : istTree 13 39 4 24=false :=
  ist_split (k:=4) (p:=24) (s:=38) (by decide) (by decide +kernel) ist_h13_48 ist_h13_49

theorem ist_h13_25 : istTree 13 39 4 25=false :=
  by decide +kernel

theorem ist_h13_12 : istTree 13 40 3 12=false :=
  ist_split (k:=3) (p:=12) (s:=39) (by decide) (by decide +kernel) ist_h13_24 ist_h13_25

theorem ist_h13_13 : istTree 13 40 3 13=false :=
  by decide +kernel

theorem ist_h13_6 : istTree 13 41 2 6=false :=
  ist_split (k:=2) (p:=6) (s:=40) (by decide) (by decide +kernel) ist_h13_12 ist_h13_13

theorem ist_h13_224 : istTree 13 36 7 224=false :=
  by decide +kernel

theorem ist_h13_450 : istTree 13 35 8 450=false :=
  by decide +kernel

theorem ist_h13_14432 : istTree 13 30 13 14432=false :=
  by decide +kernel

theorem ist_h13_28866 : istTree 13 29 14 28866=false :=
  by decide +kernel

theorem ist_h13_28867 : istTree 13 29 14 28867=false :=
  by decide +kernel

theorem ist_h13_14433 : istTree 13 30 13 14433=false :=
  ist_split (k:=13) (p:=14433) (s:=29) (by decide) (by decide +kernel) ist_h13_28866 ist_h13_28867

theorem ist_h13_7216 : istTree 13 31 12 7216=false :=
  ist_split (k:=12) (p:=7216) (s:=30) (by decide) (by decide +kernel) ist_h13_14432 ist_h13_14433

theorem ist_h13_7217 : istTree 13 31 12 7217=false :=
  by decide +kernel

theorem ist_h13_3608 : istTree 13 32 11 3608=false :=
  ist_split (k:=11) (p:=3608) (s:=31) (by decide) (by decide +kernel) ist_h13_7216 ist_h13_7217

theorem ist_h13_3609 : istTree 13 32 11 3609=false :=
  by decide +kernel

theorem ist_h13_1804 : istTree 13 33 10 1804=false :=
  ist_split (k:=10) (p:=1804) (s:=32) (by decide) (by decide +kernel) ist_h13_3608 ist_h13_3609

theorem ist_h13_1805 : istTree 13 33 10 1805=false :=
  by decide +kernel

theorem ist_h13_902 : istTree 13 34 9 902=false :=
  ist_split (k:=9) (p:=902) (s:=33) (by decide) (by decide +kernel) ist_h13_1804 ist_h13_1805

theorem ist_h13_903 : istTree 13 34 9 903=false :=
  by decide +kernel

theorem ist_h13_451 : istTree 13 35 8 451=false :=
  ist_split (k:=8) (p:=451) (s:=34) (by decide) (by decide +kernel) ist_h13_902 ist_h13_903

theorem ist_h13_225 : istTree 13 36 7 225=false :=
  ist_split (k:=7) (p:=225) (s:=35) (by decide) (by decide +kernel) ist_h13_450 ist_h13_451

theorem ist_h13_112 : istTree 13 37 6 112=false :=
  ist_split (k:=6) (p:=112) (s:=36) (by decide) (by decide +kernel) ist_h13_224 ist_h13_225

theorem ist_h13_113 : istTree 13 37 6 113=false :=
  by decide +kernel

theorem ist_h13_56 : istTree 13 38 5 56=false :=
  ist_split (k:=5) (p:=56) (s:=37) (by decide) (by decide +kernel) ist_h13_112 ist_h13_113

theorem ist_h13_57 : istTree 13 38 5 57=false :=
  by decide +kernel

theorem ist_h13_28 : istTree 13 39 4 28=false :=
  ist_split (k:=4) (p:=28) (s:=38) (by decide) (by decide +kernel) ist_h13_56 ist_h13_57

theorem ist_h13_29 : istTree 13 39 4 29=false :=
  by decide +kernel

theorem ist_h13_14 : istTree 13 40 3 14=false :=
  ist_split (k:=3) (p:=14) (s:=39) (by decide) (by decide +kernel) ist_h13_28 ist_h13_29

theorem ist_h13_480 : istTree 13 35 8 480=false :=
  by decide +kernel

theorem ist_h13_962 : istTree 13 34 9 962=false :=
  by decide +kernel

theorem ist_h13_963 : istTree 13 34 9 963=false :=
  by decide +kernel

theorem ist_h13_481 : istTree 13 35 8 481=false :=
  ist_split (k:=8) (p:=481) (s:=34) (by decide) (by decide +kernel) ist_h13_962 ist_h13_963

theorem ist_h13_240 : istTree 13 36 7 240=false :=
  ist_split (k:=7) (p:=240) (s:=35) (by decide) (by decide +kernel) ist_h13_480 ist_h13_481

theorem ist_h13_241 : istTree 13 36 7 241=false :=
  by decide +kernel

theorem ist_h13_120 : istTree 13 37 6 120=false :=
  ist_split (k:=6) (p:=120) (s:=36) (by decide) (by decide +kernel) ist_h13_240 ist_h13_241

theorem ist_h13_121 : istTree 13 37 6 121=false :=
  by decide +kernel

theorem ist_h13_60 : istTree 13 38 5 60=false :=
  ist_split (k:=5) (p:=60) (s:=37) (by decide) (by decide +kernel) ist_h13_120 ist_h13_121

theorem ist_h13_61 : istTree 13 38 5 61=false :=
  by decide +kernel

theorem ist_h13_30 : istTree 13 39 4 30=false :=
  ist_split (k:=4) (p:=30) (s:=38) (by decide) (by decide +kernel) ist_h13_60 ist_h13_61

theorem ist_h13_992 : istTree 13 34 9 992=false :=
  by decide +kernel

theorem ist_h13_1986 : istTree 13 33 10 1986=false :=
  by decide +kernel

theorem ist_h13_1987 : istTree 13 33 10 1987=false :=
  by decide +kernel

theorem ist_h13_993 : istTree 13 34 9 993=false :=
  ist_split (k:=9) (p:=993) (s:=33) (by decide) (by decide +kernel) ist_h13_1986 ist_h13_1987

theorem ist_h13_496 : istTree 13 35 8 496=false :=
  ist_split (k:=8) (p:=496) (s:=34) (by decide) (by decide +kernel) ist_h13_992 ist_h13_993

theorem ist_h13_497 : istTree 13 35 8 497=false :=
  by decide +kernel

theorem ist_h13_248 : istTree 13 36 7 248=false :=
  ist_split (k:=7) (p:=248) (s:=35) (by decide) (by decide +kernel) ist_h13_496 ist_h13_497

theorem ist_h13_249 : istTree 13 36 7 249=false :=
  by decide +kernel

theorem ist_h13_124 : istTree 13 37 6 124=false :=
  ist_split (k:=6) (p:=124) (s:=36) (by decide) (by decide +kernel) ist_h13_248 ist_h13_249

theorem ist_h13_125 : istTree 13 37 6 125=false :=
  by decide +kernel

theorem ist_h13_62 : istTree 13 38 5 62=false :=
  ist_split (k:=5) (p:=62) (s:=37) (by decide) (by decide +kernel) ist_h13_124 ist_h13_125

theorem ist_h13_63 : istTree 13 38 5 63=false :=
  by decide +kernel

theorem ist_h13_31 : istTree 13 39 4 31=false :=
  ist_split (k:=4) (p:=31) (s:=38) (by decide) (by decide +kernel) ist_h13_62 ist_h13_63

theorem ist_h13_15 : istTree 13 40 3 15=false :=
  ist_split (k:=3) (p:=15) (s:=39) (by decide) (by decide +kernel) ist_h13_30 ist_h13_31

theorem ist_h13_7 : istTree 13 41 2 7=false :=
  ist_split (k:=2) (p:=7) (s:=40) (by decide) (by decide +kernel) ist_h13_14 ist_h13_15

theorem ist_search_13 : istAll 13=true :=
  ist_all ist_h13_4 ist_h13_5 ist_h13_6 ist_h13_7

set_option maxHeartbeats 48000000

theorem ist_h17_512 : istTree 17 34 9 512=false :=
  by decide +kernel

theorem ist_h17_513 : istTree 17 34 9 513=false :=
  by decide +kernel

theorem ist_h17_256 : istTree 17 35 8 256=false :=
  ist_split (k:=8) (p:=256) (s:=34) (by decide) (by decide +kernel) ist_h17_512 ist_h17_513

theorem ist_h17_257 : istTree 17 35 8 257=false :=
  by decide +kernel

theorem ist_h17_128 : istTree 17 36 7 128=false :=
  ist_split (k:=7) (p:=128) (s:=35) (by decide) (by decide +kernel) ist_h17_256 ist_h17_257

theorem ist_h17_129 : istTree 17 36 7 129=false :=
  by decide +kernel

theorem ist_h17_64 : istTree 17 37 6 64=false :=
  ist_split (k:=6) (p:=64) (s:=36) (by decide) (by decide +kernel) ist_h17_128 ist_h17_129

theorem ist_h17_65 : istTree 17 37 6 65=false :=
  by decide +kernel

theorem ist_h17_32 : istTree 17 38 5 32=false :=
  ist_split (k:=5) (p:=32) (s:=37) (by decide) (by decide +kernel) ist_h17_64 ist_h17_65

theorem ist_h17_33 : istTree 17 38 5 33=false :=
  by decide +kernel

theorem ist_h17_16 : istTree 17 39 4 16=false :=
  ist_split (k:=4) (p:=16) (s:=38) (by decide) (by decide +kernel) ist_h17_32 ist_h17_33

theorem ist_h17_17 : istTree 17 39 4 17=false :=
  by decide +kernel

theorem ist_h17_8 : istTree 17 40 3 8=false :=
  ist_split (k:=3) (p:=8) (s:=39) (by decide) (by decide +kernel) ist_h17_16 ist_h17_17

theorem ist_h17_9 : istTree 17 40 3 9=false :=
  by decide +kernel

theorem ist_h17_4 : istTree 17 41 2 4=false :=
  ist_split (k:=2) (p:=4) (s:=40) (by decide) (by decide +kernel) ist_h17_8 ist_h17_9

theorem ist_h17_5 : istTree 17 41 2 5=false :=
  by decide +kernel

theorem ist_h17_6 : istTree 17 41 2 6=false :=
  by decide +kernel

theorem ist_h17_3584 : istTree 17 32 11 3584=false :=
  by decide +kernel

theorem ist_h17_7170 : istTree 17 31 12 7170=false :=
  by decide +kernel

theorem ist_h17_7171 : istTree 17 31 12 7171=false :=
  by decide +kernel

theorem ist_h17_3585 : istTree 17 32 11 3585=false :=
  ist_split (k:=11) (p:=3585) (s:=31) (by decide) (by decide +kernel) ist_h17_7170 ist_h17_7171

theorem ist_h17_1792 : istTree 17 33 10 1792=false :=
  ist_split (k:=10) (p:=1792) (s:=32) (by decide) (by decide +kernel) ist_h17_3584 ist_h17_3585

theorem ist_h17_1793 : istTree 17 33 10 1793=false :=
  by decide +kernel

theorem ist_h17_896 : istTree 17 34 9 896=false :=
  ist_split (k:=9) (p:=896) (s:=33) (by decide) (by decide +kernel) ist_h17_1792 ist_h17_1793

theorem ist_h17_897 : istTree 17 34 9 897=false :=
  by decide +kernel

theorem ist_h17_448 : istTree 17 35 8 448=false :=
  ist_split (k:=8) (p:=448) (s:=34) (by decide) (by decide +kernel) ist_h17_896 ist_h17_897

theorem ist_h17_449 : istTree 17 35 8 449=false :=
  by decide +kernel

theorem ist_h17_224 : istTree 17 36 7 224=false :=
  ist_split (k:=7) (p:=224) (s:=35) (by decide) (by decide +kernel) ist_h17_448 ist_h17_449

theorem ist_h17_225 : istTree 17 36 7 225=false :=
  by decide +kernel

theorem ist_h17_112 : istTree 17 37 6 112=false :=
  ist_split (k:=6) (p:=112) (s:=36) (by decide) (by decide +kernel) ist_h17_224 ist_h17_225

theorem ist_h17_113 : istTree 17 37 6 113=false :=
  by decide +kernel

theorem ist_h17_56 : istTree 17 38 5 56=false :=
  ist_split (k:=5) (p:=56) (s:=37) (by decide) (by decide +kernel) ist_h17_112 ist_h17_113

theorem ist_h17_57 : istTree 17 38 5 57=false :=
  by decide +kernel

theorem ist_h17_28 : istTree 17 39 4 28=false :=
  ist_split (k:=4) (p:=28) (s:=38) (by decide) (by decide +kernel) ist_h17_56 ist_h17_57

theorem ist_h17_29 : istTree 17 39 4 29=false :=
  by decide +kernel

theorem ist_h17_14 : istTree 17 40 3 14=false :=
  ist_split (k:=3) (p:=14) (s:=39) (by decide) (by decide +kernel) ist_h17_28 ist_h17_29

theorem ist_h17_480 : istTree 17 35 8 480=false :=
  by decide +kernel

theorem ist_h17_481 : istTree 17 35 8 481=false :=
  by decide +kernel

theorem ist_h17_240 : istTree 17 36 7 240=false :=
  ist_split (k:=7) (p:=240) (s:=35) (by decide) (by decide +kernel) ist_h17_480 ist_h17_481

theorem ist_h17_241 : istTree 17 36 7 241=false :=
  by decide +kernel

theorem ist_h17_120 : istTree 17 37 6 120=false :=
  ist_split (k:=6) (p:=120) (s:=36) (by decide) (by decide +kernel) ist_h17_240 ist_h17_241

theorem ist_h17_121 : istTree 17 37 6 121=false :=
  by decide +kernel

theorem ist_h17_60 : istTree 17 38 5 60=false :=
  ist_split (k:=5) (p:=60) (s:=37) (by decide) (by decide +kernel) ist_h17_120 ist_h17_121

theorem ist_h17_61 : istTree 17 38 5 61=false :=
  by decide +kernel

theorem ist_h17_30 : istTree 17 39 4 30=false :=
  ist_split (k:=4) (p:=30) (s:=38) (by decide) (by decide +kernel) ist_h17_60 ist_h17_61

theorem ist_h17_31 : istTree 17 39 4 31=false :=
  by decide +kernel

theorem ist_h17_15 : istTree 17 40 3 15=false :=
  ist_split (k:=3) (p:=15) (s:=39) (by decide) (by decide +kernel) ist_h17_30 ist_h17_31

theorem ist_h17_7 : istTree 17 41 2 7=false :=
  ist_split (k:=2) (p:=7) (s:=40) (by decide) (by decide +kernel) ist_h17_14 ist_h17_15

theorem ist_search_17 : istAll 17=true :=
  ist_all ist_h17_4 ist_h17_5 ist_h17_6 ist_h17_7

#print axioms ist_h13_32
#print axioms ist_h13_66
#print axioms ist_h13_2144
#print axioms ist_h13_2145
#print axioms ist_h13_1072
#print axioms ist_h13_1073
#print axioms ist_h13_536
#print axioms ist_h13_537
#print axioms ist_h13_268
#print axioms ist_h13_269
#print axioms ist_h13_134
#print axioms ist_h13_135
#print axioms ist_h13_67
#print axioms ist_h13_33
#print axioms ist_h13_16
#print axioms ist_h13_17
#print axioms ist_h13_8
#print axioms ist_h13_9
#print axioms ist_h13_4
#print axioms ist_h13_5
#print axioms ist_h13_24576
#print axioms ist_h13_24577
#print axioms ist_h13_12288
#print axioms ist_h13_12289
#print axioms ist_h13_6144
#print axioms ist_h13_6145
#print axioms ist_h13_3072
#print axioms ist_h13_3073
#print axioms ist_h13_1536
#print axioms ist_h13_1537
#print axioms ist_h13_768
#print axioms ist_h13_769
#print axioms ist_h13_384
#print axioms ist_h13_385
#print axioms ist_h13_192
#print axioms ist_h13_193
#print axioms ist_h13_96
#print axioms ist_h13_194
#print axioms ist_h13_390
#print axioms ist_h13_391
#print axioms ist_h13_195
#print axioms ist_h13_97
#print axioms ist_h13_48
#print axioms ist_h13_49
#print axioms ist_h13_24
#print axioms ist_h13_25
#print axioms ist_h13_12
#print axioms ist_h13_13
#print axioms ist_h13_6
#print axioms ist_h13_224
#print axioms ist_h13_450
#print axioms ist_h13_14432
#print axioms ist_h13_28866
#print axioms ist_h13_28867
#print axioms ist_h13_14433
#print axioms ist_h13_7216
#print axioms ist_h13_7217
#print axioms ist_h13_3608
#print axioms ist_h13_3609
#print axioms ist_h13_1804
#print axioms ist_h13_1805
#print axioms ist_h13_902
#print axioms ist_h13_903
#print axioms ist_h13_451
#print axioms ist_h13_225
#print axioms ist_h13_112
#print axioms ist_h13_113
#print axioms ist_h13_56
#print axioms ist_h13_57
#print axioms ist_h13_28
#print axioms ist_h13_29
#print axioms ist_h13_14
#print axioms ist_h13_480
#print axioms ist_h13_962
#print axioms ist_h13_963
#print axioms ist_h13_481
#print axioms ist_h13_240
#print axioms ist_h13_241
#print axioms ist_h13_120
#print axioms ist_h13_121
#print axioms ist_h13_60
#print axioms ist_h13_61
#print axioms ist_h13_30
#print axioms ist_h13_992
#print axioms ist_h13_1986
#print axioms ist_h13_1987
#print axioms ist_h13_993
#print axioms ist_h13_496
#print axioms ist_h13_497
#print axioms ist_h13_248
#print axioms ist_h13_249
#print axioms ist_h13_124
#print axioms ist_h13_125
#print axioms ist_h13_62
#print axioms ist_h13_63
#print axioms ist_h13_31
#print axioms ist_h13_15
#print axioms ist_h13_7
#print axioms ist_search_13
#print axioms ist_h17_512
#print axioms ist_h17_513
#print axioms ist_h17_256
#print axioms ist_h17_257
#print axioms ist_h17_128
#print axioms ist_h17_129
#print axioms ist_h17_64
#print axioms ist_h17_65
#print axioms ist_h17_32
#print axioms ist_h17_33
#print axioms ist_h17_16
#print axioms ist_h17_17
#print axioms ist_h17_8
#print axioms ist_h17_9
#print axioms ist_h17_4
#print axioms ist_h17_5
#print axioms ist_h17_6
#print axioms ist_h17_3584
#print axioms ist_h17_7170
#print axioms ist_h17_7171
#print axioms ist_h17_3585
#print axioms ist_h17_1792
#print axioms ist_h17_1793
#print axioms ist_h17_896
#print axioms ist_h17_897
#print axioms ist_h17_448
#print axioms ist_h17_449
#print axioms ist_h17_224
#print axioms ist_h17_225
#print axioms ist_h17_112
#print axioms ist_h17_113
#print axioms ist_h17_56
#print axioms ist_h17_57
#print axioms ist_h17_28
#print axioms ist_h17_29
#print axioms ist_h17_14
#print axioms ist_h17_480
#print axioms ist_h17_481
#print axioms ist_h17_240
#print axioms ist_h17_241
#print axioms ist_h17_120
#print axioms ist_h17_121
#print axioms ist_h17_60
#print axioms ist_h17_61
#print axioms ist_h17_30
#print axioms ist_h17_31
#print axioms ist_h17_15
#print axioms ist_h17_7
#print axioms ist_search_17

end FiveSeedForest
