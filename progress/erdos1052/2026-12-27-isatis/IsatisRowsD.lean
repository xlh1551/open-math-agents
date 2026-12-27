import IsatisTree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 48000000

theorem ist_h49_32 : istTree 49 38 5 32=false :=
  by decide +kernel

theorem ist_h49_1056 : istTree 49 33 10 1056=false :=
  by decide +kernel

theorem ist_h49_1057 : istTree 49 33 10 1057=false :=
  by decide +kernel

theorem ist_h49_528 : istTree 49 34 9 528=false :=
  ist_split (k:=9) (p:=528) (s:=33) (by decide) (by decide +kernel) ist_h49_1056 ist_h49_1057

theorem ist_h49_529 : istTree 49 34 9 529=false :=
  by decide +kernel

theorem ist_h49_264 : istTree 49 35 8 264=false :=
  ist_split (k:=8) (p:=264) (s:=34) (by decide) (by decide +kernel) ist_h49_528 ist_h49_529

theorem ist_h49_265 : istTree 49 35 8 265=false :=
  by decide +kernel

theorem ist_h49_132 : istTree 49 36 7 132=false :=
  ist_split (k:=7) (p:=132) (s:=35) (by decide) (by decide +kernel) ist_h49_264 ist_h49_265

theorem ist_h49_133 : istTree 49 36 7 133=false :=
  by decide +kernel

theorem ist_h49_66 : istTree 49 37 6 66=false :=
  ist_split (k:=6) (p:=66) (s:=36) (by decide) (by decide +kernel) ist_h49_132 ist_h49_133

theorem ist_h49_2144 : istTree 49 32 11 2144=false :=
  by decide +kernel

theorem ist_h49_4290 : istTree 49 31 12 4290=false :=
  by decide +kernel

theorem ist_h49_8582 : istTree 49 30 13 8582=false :=
  by decide +kernel

theorem ist_h49_17166 : istTree 49 29 14 17166=false :=
  by decide +kernel

theorem ist_h49_34334 : istTree 49 28 15 34334=false :=
  by decide +kernel

theorem ist_h49_34335 : istTree 49 28 15 34335=false :=
  by decide +kernel

theorem ist_h49_17167 : istTree 49 29 14 17167=false :=
  ist_split (k:=14) (p:=17167) (s:=28) (by decide) (by decide +kernel) ist_h49_34334 ist_h49_34335

theorem ist_h49_8583 : istTree 49 30 13 8583=false :=
  ist_split (k:=13) (p:=8583) (s:=29) (by decide) (by decide +kernel) ist_h49_17166 ist_h49_17167

theorem ist_h49_4291 : istTree 49 31 12 4291=false :=
  ist_split (k:=12) (p:=4291) (s:=30) (by decide) (by decide +kernel) ist_h49_8582 ist_h49_8583

theorem ist_h49_2145 : istTree 49 32 11 2145=false :=
  ist_split (k:=11) (p:=2145) (s:=31) (by decide) (by decide +kernel) ist_h49_4290 ist_h49_4291

theorem ist_h49_1072 : istTree 49 33 10 1072=false :=
  ist_split (k:=10) (p:=1072) (s:=32) (by decide) (by decide +kernel) ist_h49_2144 ist_h49_2145

theorem ist_h49_1073 : istTree 49 33 10 1073=false :=
  by decide +kernel

theorem ist_h49_536 : istTree 49 34 9 536=false :=
  ist_split (k:=9) (p:=536) (s:=33) (by decide) (by decide +kernel) ist_h49_1072 ist_h49_1073

theorem ist_h49_537 : istTree 49 34 9 537=false :=
  by decide +kernel

theorem ist_h49_268 : istTree 49 35 8 268=false :=
  ist_split (k:=8) (p:=268) (s:=34) (by decide) (by decide +kernel) ist_h49_536 ist_h49_537

theorem ist_h49_269 : istTree 49 35 8 269=false :=
  by decide +kernel

theorem ist_h49_134 : istTree 49 36 7 134=false :=
  ist_split (k:=7) (p:=134) (s:=35) (by decide) (by decide +kernel) ist_h49_268 ist_h49_269

theorem ist_h49_135 : istTree 49 36 7 135=false :=
  by decide +kernel

theorem ist_h49_67 : istTree 49 37 6 67=false :=
  ist_split (k:=6) (p:=67) (s:=36) (by decide) (by decide +kernel) ist_h49_134 ist_h49_135

theorem ist_h49_33 : istTree 49 38 5 33=false :=
  ist_split (k:=5) (p:=33) (s:=37) (by decide) (by decide +kernel) ist_h49_66 ist_h49_67

theorem ist_h49_16 : istTree 49 39 4 16=false :=
  ist_split (k:=4) (p:=16) (s:=38) (by decide) (by decide +kernel) ist_h49_32 ist_h49_33

theorem ist_h49_17 : istTree 49 39 4 17=false :=
  by decide +kernel

theorem ist_h49_8 : istTree 49 40 3 8=false :=
  ist_split (k:=3) (p:=8) (s:=39) (by decide) (by decide +kernel) ist_h49_16 ist_h49_17

theorem ist_h49_9 : istTree 49 40 3 9=false :=
  by decide +kernel

theorem ist_h49_4 : istTree 49 41 2 4=false :=
  ist_split (k:=2) (p:=4) (s:=40) (by decide) (by decide +kernel) ist_h49_8 ist_h49_9

theorem ist_h49_5 : istTree 49 41 2 5=false :=
  by decide +kernel

theorem ist_h49_24576 : istTree 49 29 14 24576=false :=
  by decide +kernel

theorem ist_h49_24577 : istTree 49 29 14 24577=false :=
  by decide +kernel

theorem ist_h49_12288 : istTree 49 30 13 12288=false :=
  ist_split (k:=13) (p:=12288) (s:=29) (by decide) (by decide +kernel) ist_h49_24576 ist_h49_24577

theorem ist_h49_12289 : istTree 49 30 13 12289=false :=
  by decide +kernel

theorem ist_h49_6144 : istTree 49 31 12 6144=false :=
  ist_split (k:=12) (p:=6144) (s:=30) (by decide) (by decide +kernel) ist_h49_12288 ist_h49_12289

theorem ist_h49_6145 : istTree 49 31 12 6145=false :=
  by decide +kernel

theorem ist_h49_3072 : istTree 49 32 11 3072=false :=
  ist_split (k:=11) (p:=3072) (s:=31) (by decide) (by decide +kernel) ist_h49_6144 ist_h49_6145

theorem ist_h49_3073 : istTree 49 32 11 3073=false :=
  by decide +kernel

theorem ist_h49_1536 : istTree 49 33 10 1536=false :=
  ist_split (k:=10) (p:=1536) (s:=32) (by decide) (by decide +kernel) ist_h49_3072 ist_h49_3073

theorem ist_h49_1537 : istTree 49 33 10 1537=false :=
  by decide +kernel

theorem ist_h49_768 : istTree 49 34 9 768=false :=
  ist_split (k:=9) (p:=768) (s:=33) (by decide) (by decide +kernel) ist_h49_1536 ist_h49_1537

theorem ist_h49_769 : istTree 49 34 9 769=false :=
  by decide +kernel

theorem ist_h49_384 : istTree 49 35 8 384=false :=
  ist_split (k:=8) (p:=384) (s:=34) (by decide) (by decide +kernel) ist_h49_768 ist_h49_769

theorem ist_h49_385 : istTree 49 35 8 385=false :=
  by decide +kernel

theorem ist_h49_192 : istTree 49 36 7 192=false :=
  ist_split (k:=7) (p:=192) (s:=35) (by decide) (by decide +kernel) ist_h49_384 ist_h49_385

theorem ist_h49_193 : istTree 49 36 7 193=false :=
  by decide +kernel

theorem ist_h49_96 : istTree 49 37 6 96=false :=
  ist_split (k:=6) (p:=96) (s:=36) (by decide) (by decide +kernel) ist_h49_192 ist_h49_193

theorem ist_h49_194 : istTree 49 36 7 194=false :=
  by decide +kernel

theorem ist_h49_390 : istTree 49 35 8 390=false :=
  by decide +kernel

theorem ist_h49_391 : istTree 49 35 8 391=false :=
  by decide +kernel

theorem ist_h49_195 : istTree 49 36 7 195=false :=
  ist_split (k:=7) (p:=195) (s:=35) (by decide) (by decide +kernel) ist_h49_390 ist_h49_391

theorem ist_h49_97 : istTree 49 37 6 97=false :=
  ist_split (k:=6) (p:=97) (s:=36) (by decide) (by decide +kernel) ist_h49_194 ist_h49_195

theorem ist_h49_48 : istTree 49 38 5 48=false :=
  ist_split (k:=5) (p:=48) (s:=37) (by decide) (by decide +kernel) ist_h49_96 ist_h49_97

theorem ist_h49_49 : istTree 49 38 5 49=false :=
  by decide +kernel

theorem ist_h49_24 : istTree 49 39 4 24=false :=
  ist_split (k:=4) (p:=24) (s:=38) (by decide) (by decide +kernel) ist_h49_48 ist_h49_49

theorem ist_h49_25 : istTree 49 39 4 25=false :=
  by decide +kernel

theorem ist_h49_12 : istTree 49 40 3 12=false :=
  ist_split (k:=3) (p:=12) (s:=39) (by decide) (by decide +kernel) ist_h49_24 ist_h49_25

theorem ist_h49_13 : istTree 49 40 3 13=false :=
  by decide +kernel

theorem ist_h49_6 : istTree 49 41 2 6=false :=
  ist_split (k:=2) (p:=6) (s:=40) (by decide) (by decide +kernel) ist_h49_12 ist_h49_13

theorem ist_h49_224 : istTree 49 36 7 224=false :=
  by decide +kernel

theorem ist_h49_450 : istTree 49 35 8 450=false :=
  by decide +kernel

theorem ist_h49_902 : istTree 49 34 9 902=false :=
  by decide +kernel

theorem ist_h49_903 : istTree 49 34 9 903=false :=
  by decide +kernel

theorem ist_h49_451 : istTree 49 35 8 451=false :=
  ist_split (k:=8) (p:=451) (s:=34) (by decide) (by decide +kernel) ist_h49_902 ist_h49_903

theorem ist_h49_225 : istTree 49 36 7 225=false :=
  ist_split (k:=7) (p:=225) (s:=35) (by decide) (by decide +kernel) ist_h49_450 ist_h49_451

theorem ist_h49_112 : istTree 49 37 6 112=false :=
  ist_split (k:=6) (p:=112) (s:=36) (by decide) (by decide +kernel) ist_h49_224 ist_h49_225

theorem ist_h49_113 : istTree 49 37 6 113=false :=
  by decide +kernel

theorem ist_h49_56 : istTree 49 38 5 56=false :=
  ist_split (k:=5) (p:=56) (s:=37) (by decide) (by decide +kernel) ist_h49_112 ist_h49_113

theorem ist_h49_57 : istTree 49 38 5 57=false :=
  by decide +kernel

theorem ist_h49_28 : istTree 49 39 4 28=false :=
  ist_split (k:=4) (p:=28) (s:=38) (by decide) (by decide +kernel) ist_h49_56 ist_h49_57

theorem ist_h49_29 : istTree 49 39 4 29=false :=
  by decide +kernel

theorem ist_h49_14 : istTree 49 40 3 14=false :=
  ist_split (k:=3) (p:=14) (s:=39) (by decide) (by decide +kernel) ist_h49_28 ist_h49_29

theorem ist_h49_15 : istTree 49 40 3 15=false :=
  by decide +kernel

theorem ist_h49_7 : istTree 49 41 2 7=false :=
  ist_split (k:=2) (p:=7) (s:=40) (by decide) (by decide +kernel) ist_h49_14 ist_h49_15

theorem ist_search_49 : istAll 49=true :=
  ist_all ist_h49_4 ist_h49_5 ist_h49_6 ist_h49_7

set_option maxHeartbeats 48000000

theorem ist_h53_512 : istTree 53 34 9 512=false :=
  by decide +kernel

theorem ist_h53_1026 : istTree 53 33 10 1026=false :=
  by decide +kernel

theorem ist_h53_1027 : istTree 53 33 10 1027=false :=
  by decide +kernel

theorem ist_h53_513 : istTree 53 34 9 513=false :=
  ist_split (k:=9) (p:=513) (s:=33) (by decide) (by decide +kernel) ist_h53_1026 ist_h53_1027

theorem ist_h53_256 : istTree 53 35 8 256=false :=
  ist_split (k:=8) (p:=256) (s:=34) (by decide) (by decide +kernel) ist_h53_512 ist_h53_513

theorem ist_h53_257 : istTree 53 35 8 257=false :=
  by decide +kernel

theorem ist_h53_128 : istTree 53 36 7 128=false :=
  ist_split (k:=7) (p:=128) (s:=35) (by decide) (by decide +kernel) ist_h53_256 ist_h53_257

theorem ist_h53_129 : istTree 53 36 7 129=false :=
  by decide +kernel

theorem ist_h53_64 : istTree 53 37 6 64=false :=
  ist_split (k:=6) (p:=64) (s:=36) (by decide) (by decide +kernel) ist_h53_128 ist_h53_129

theorem ist_h53_65 : istTree 53 37 6 65=false :=
  by decide +kernel

theorem ist_h53_32 : istTree 53 38 5 32=false :=
  ist_split (k:=5) (p:=32) (s:=37) (by decide) (by decide +kernel) ist_h53_64 ist_h53_65

theorem ist_h53_1056 : istTree 53 33 10 1056=false :=
  by decide +kernel

theorem ist_h53_1057 : istTree 53 33 10 1057=false :=
  by decide +kernel

theorem ist_h53_528 : istTree 53 34 9 528=false :=
  ist_split (k:=9) (p:=528) (s:=33) (by decide) (by decide +kernel) ist_h53_1056 ist_h53_1057

theorem ist_h53_529 : istTree 53 34 9 529=false :=
  by decide +kernel

theorem ist_h53_264 : istTree 53 35 8 264=false :=
  ist_split (k:=8) (p:=264) (s:=34) (by decide) (by decide +kernel) ist_h53_528 ist_h53_529

theorem ist_h53_265 : istTree 53 35 8 265=false :=
  by decide +kernel

theorem ist_h53_132 : istTree 53 36 7 132=false :=
  ist_split (k:=7) (p:=132) (s:=35) (by decide) (by decide +kernel) ist_h53_264 ist_h53_265

theorem ist_h53_133 : istTree 53 36 7 133=false :=
  by decide +kernel

theorem ist_h53_66 : istTree 53 37 6 66=false :=
  ist_split (k:=6) (p:=66) (s:=36) (by decide) (by decide +kernel) ist_h53_132 ist_h53_133

theorem ist_h53_67 : istTree 53 37 6 67=false :=
  by decide +kernel

theorem ist_h53_33 : istTree 53 38 5 33=false :=
  ist_split (k:=5) (p:=33) (s:=37) (by decide) (by decide +kernel) ist_h53_66 ist_h53_67

theorem ist_h53_16 : istTree 53 39 4 16=false :=
  ist_split (k:=4) (p:=16) (s:=38) (by decide) (by decide +kernel) ist_h53_32 ist_h53_33

theorem ist_h53_17 : istTree 53 39 4 17=false :=
  by decide +kernel

theorem ist_h53_8 : istTree 53 40 3 8=false :=
  ist_split (k:=3) (p:=8) (s:=39) (by decide) (by decide +kernel) ist_h53_16 ist_h53_17

theorem ist_h53_9 : istTree 53 40 3 9=false :=
  by decide +kernel

theorem ist_h53_4 : istTree 53 41 2 4=false :=
  ist_split (k:=2) (p:=4) (s:=40) (by decide) (by decide +kernel) ist_h53_8 ist_h53_9

theorem ist_h53_5 : istTree 53 41 2 5=false :=
  by decide +kernel

theorem ist_h53_96 : istTree 53 37 6 96=false :=
  by decide +kernel

theorem ist_h53_3104 : istTree 53 32 11 3104=false :=
  by decide +kernel

theorem ist_h53_6210 : istTree 53 31 12 6210=false :=
  by decide +kernel

theorem ist_h53_6211 : istTree 53 31 12 6211=false :=
  by decide +kernel

theorem ist_h53_3105 : istTree 53 32 11 3105=false :=
  ist_split (k:=11) (p:=3105) (s:=31) (by decide) (by decide +kernel) ist_h53_6210 ist_h53_6211

theorem ist_h53_1552 : istTree 53 33 10 1552=false :=
  ist_split (k:=10) (p:=1552) (s:=32) (by decide) (by decide +kernel) ist_h53_3104 ist_h53_3105

theorem ist_h53_1553 : istTree 53 33 10 1553=false :=
  by decide +kernel

theorem ist_h53_776 : istTree 53 34 9 776=false :=
  ist_split (k:=9) (p:=776) (s:=33) (by decide) (by decide +kernel) ist_h53_1552 ist_h53_1553

theorem ist_h53_777 : istTree 53 34 9 777=false :=
  by decide +kernel

theorem ist_h53_388 : istTree 53 35 8 388=false :=
  ist_split (k:=8) (p:=388) (s:=34) (by decide) (by decide +kernel) ist_h53_776 ist_h53_777

theorem ist_h53_389 : istTree 53 35 8 389=false :=
  by decide +kernel

theorem ist_h53_194 : istTree 53 36 7 194=false :=
  ist_split (k:=7) (p:=194) (s:=35) (by decide) (by decide +kernel) ist_h53_388 ist_h53_389

theorem ist_h53_195 : istTree 53 36 7 195=false :=
  by decide +kernel

theorem ist_h53_97 : istTree 53 37 6 97=false :=
  ist_split (k:=6) (p:=97) (s:=36) (by decide) (by decide +kernel) ist_h53_194 ist_h53_195

theorem ist_h53_48 : istTree 53 38 5 48=false :=
  ist_split (k:=5) (p:=48) (s:=37) (by decide) (by decide +kernel) ist_h53_96 ist_h53_97

theorem ist_h53_49 : istTree 53 38 5 49=false :=
  by decide +kernel

theorem ist_h53_24 : istTree 53 39 4 24=false :=
  ist_split (k:=4) (p:=24) (s:=38) (by decide) (by decide +kernel) ist_h53_48 ist_h53_49

theorem ist_h53_25 : istTree 53 39 4 25=false :=
  by decide +kernel

theorem ist_h53_12 : istTree 53 40 3 12=false :=
  ist_split (k:=3) (p:=12) (s:=39) (by decide) (by decide +kernel) ist_h53_24 ist_h53_25

theorem ist_h53_13 : istTree 53 40 3 13=false :=
  by decide +kernel

theorem ist_h53_6 : istTree 53 41 2 6=false :=
  ist_split (k:=2) (p:=6) (s:=40) (by decide) (by decide +kernel) ist_h53_12 ist_h53_13

theorem ist_h53_14 : istTree 53 40 3 14=false :=
  by decide +kernel

theorem ist_h53_480 : istTree 53 35 8 480=false :=
  by decide +kernel

theorem ist_h53_481 : istTree 53 35 8 481=false :=
  by decide +kernel

theorem ist_h53_240 : istTree 53 36 7 240=false :=
  ist_split (k:=7) (p:=240) (s:=35) (by decide) (by decide +kernel) ist_h53_480 ist_h53_481

theorem ist_h53_241 : istTree 53 36 7 241=false :=
  by decide +kernel

theorem ist_h53_120 : istTree 53 37 6 120=false :=
  ist_split (k:=6) (p:=120) (s:=36) (by decide) (by decide +kernel) ist_h53_240 ist_h53_241

theorem ist_h53_121 : istTree 53 37 6 121=false :=
  by decide +kernel

theorem ist_h53_60 : istTree 53 38 5 60=false :=
  ist_split (k:=5) (p:=60) (s:=37) (by decide) (by decide +kernel) ist_h53_120 ist_h53_121

theorem ist_h53_61 : istTree 53 38 5 61=false :=
  by decide +kernel

theorem ist_h53_30 : istTree 53 39 4 30=false :=
  ist_split (k:=4) (p:=30) (s:=38) (by decide) (by decide +kernel) ist_h53_60 ist_h53_61

theorem ist_h53_31 : istTree 53 39 4 31=false :=
  by decide +kernel

theorem ist_h53_15 : istTree 53 40 3 15=false :=
  ist_split (k:=3) (p:=15) (s:=39) (by decide) (by decide +kernel) ist_h53_30 ist_h53_31

theorem ist_h53_7 : istTree 53 41 2 7=false :=
  ist_split (k:=2) (p:=7) (s:=40) (by decide) (by decide +kernel) ist_h53_14 ist_h53_15

theorem ist_search_53 : istAll 53=true :=
  ist_all ist_h53_4 ist_h53_5 ist_h53_6 ist_h53_7

#print axioms ist_h49_32
#print axioms ist_h49_1056
#print axioms ist_h49_1057
#print axioms ist_h49_528
#print axioms ist_h49_529
#print axioms ist_h49_264
#print axioms ist_h49_265
#print axioms ist_h49_132
#print axioms ist_h49_133
#print axioms ist_h49_66
#print axioms ist_h49_2144
#print axioms ist_h49_4290
#print axioms ist_h49_8582
#print axioms ist_h49_17166
#print axioms ist_h49_34334
#print axioms ist_h49_34335
#print axioms ist_h49_17167
#print axioms ist_h49_8583
#print axioms ist_h49_4291
#print axioms ist_h49_2145
#print axioms ist_h49_1072
#print axioms ist_h49_1073
#print axioms ist_h49_536
#print axioms ist_h49_537
#print axioms ist_h49_268
#print axioms ist_h49_269
#print axioms ist_h49_134
#print axioms ist_h49_135
#print axioms ist_h49_67
#print axioms ist_h49_33
#print axioms ist_h49_16
#print axioms ist_h49_17
#print axioms ist_h49_8
#print axioms ist_h49_9
#print axioms ist_h49_4
#print axioms ist_h49_5
#print axioms ist_h49_24576
#print axioms ist_h49_24577
#print axioms ist_h49_12288
#print axioms ist_h49_12289
#print axioms ist_h49_6144
#print axioms ist_h49_6145
#print axioms ist_h49_3072
#print axioms ist_h49_3073
#print axioms ist_h49_1536
#print axioms ist_h49_1537
#print axioms ist_h49_768
#print axioms ist_h49_769
#print axioms ist_h49_384
#print axioms ist_h49_385
#print axioms ist_h49_192
#print axioms ist_h49_193
#print axioms ist_h49_96
#print axioms ist_h49_194
#print axioms ist_h49_390
#print axioms ist_h49_391
#print axioms ist_h49_195
#print axioms ist_h49_97
#print axioms ist_h49_48
#print axioms ist_h49_49
#print axioms ist_h49_24
#print axioms ist_h49_25
#print axioms ist_h49_12
#print axioms ist_h49_13
#print axioms ist_h49_6
#print axioms ist_h49_224
#print axioms ist_h49_450
#print axioms ist_h49_902
#print axioms ist_h49_903
#print axioms ist_h49_451
#print axioms ist_h49_225
#print axioms ist_h49_112
#print axioms ist_h49_113
#print axioms ist_h49_56
#print axioms ist_h49_57
#print axioms ist_h49_28
#print axioms ist_h49_29
#print axioms ist_h49_14
#print axioms ist_h49_15
#print axioms ist_h49_7
#print axioms ist_search_49
#print axioms ist_h53_512
#print axioms ist_h53_1026
#print axioms ist_h53_1027
#print axioms ist_h53_513
#print axioms ist_h53_256
#print axioms ist_h53_257
#print axioms ist_h53_128
#print axioms ist_h53_129
#print axioms ist_h53_64
#print axioms ist_h53_65
#print axioms ist_h53_32
#print axioms ist_h53_1056
#print axioms ist_h53_1057
#print axioms ist_h53_528
#print axioms ist_h53_529
#print axioms ist_h53_264
#print axioms ist_h53_265
#print axioms ist_h53_132
#print axioms ist_h53_133
#print axioms ist_h53_66
#print axioms ist_h53_67
#print axioms ist_h53_33
#print axioms ist_h53_16
#print axioms ist_h53_17
#print axioms ist_h53_8
#print axioms ist_h53_9
#print axioms ist_h53_4
#print axioms ist_h53_5
#print axioms ist_h53_96
#print axioms ist_h53_3104
#print axioms ist_h53_6210
#print axioms ist_h53_6211
#print axioms ist_h53_3105
#print axioms ist_h53_1552
#print axioms ist_h53_1553
#print axioms ist_h53_776
#print axioms ist_h53_777
#print axioms ist_h53_388
#print axioms ist_h53_389
#print axioms ist_h53_194
#print axioms ist_h53_195
#print axioms ist_h53_97
#print axioms ist_h53_48
#print axioms ist_h53_49
#print axioms ist_h53_24
#print axioms ist_h53_25
#print axioms ist_h53_12
#print axioms ist_h53_13
#print axioms ist_h53_6
#print axioms ist_h53_14
#print axioms ist_h53_480
#print axioms ist_h53_481
#print axioms ist_h53_240
#print axioms ist_h53_241
#print axioms ist_h53_120
#print axioms ist_h53_121
#print axioms ist_h53_60
#print axioms ist_h53_61
#print axioms ist_h53_30
#print axioms ist_h53_31
#print axioms ist_h53_15
#print axioms ist_h53_7
#print axioms ist_search_53

end FiveSeedForest
