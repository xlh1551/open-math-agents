import IsatisTree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 48000000

theorem ist_h29_512 : istTree 29 34 9 512=false :=
  by decide +kernel

theorem ist_h29_1026 : istTree 29 33 10 1026=false :=
  by decide +kernel

theorem ist_h29_2054 : istTree 29 32 11 2054=false :=
  by decide +kernel

theorem ist_h29_4110 : istTree 29 31 12 4110=false :=
  by decide +kernel

theorem ist_h29_4111 : istTree 29 31 12 4111=false :=
  by decide +kernel

theorem ist_h29_2055 : istTree 29 32 11 2055=false :=
  ist_split (k:=11) (p:=2055) (s:=31) (by decide) (by decide +kernel) ist_h29_4110 ist_h29_4111

theorem ist_h29_1027 : istTree 29 33 10 1027=false :=
  ist_split (k:=10) (p:=1027) (s:=32) (by decide) (by decide +kernel) ist_h29_2054 ist_h29_2055

theorem ist_h29_513 : istTree 29 34 9 513=false :=
  ist_split (k:=9) (p:=513) (s:=33) (by decide) (by decide +kernel) ist_h29_1026 ist_h29_1027

theorem ist_h29_256 : istTree 29 35 8 256=false :=
  ist_split (k:=8) (p:=256) (s:=34) (by decide) (by decide +kernel) ist_h29_512 ist_h29_513

theorem ist_h29_257 : istTree 29 35 8 257=false :=
  by decide +kernel

theorem ist_h29_128 : istTree 29 36 7 128=false :=
  ist_split (k:=7) (p:=128) (s:=35) (by decide) (by decide +kernel) ist_h29_256 ist_h29_257

theorem ist_h29_129 : istTree 29 36 7 129=false :=
  by decide +kernel

theorem ist_h29_64 : istTree 29 37 6 64=false :=
  ist_split (k:=6) (p:=64) (s:=36) (by decide) (by decide +kernel) ist_h29_128 ist_h29_129

theorem ist_h29_65 : istTree 29 37 6 65=false :=
  by decide +kernel

theorem ist_h29_32 : istTree 29 38 5 32=false :=
  ist_split (k:=5) (p:=32) (s:=37) (by decide) (by decide +kernel) ist_h29_64 ist_h29_65

theorem ist_h29_1056 : istTree 29 33 10 1056=false :=
  by decide +kernel

theorem ist_h29_1057 : istTree 29 33 10 1057=false :=
  by decide +kernel

theorem ist_h29_528 : istTree 29 34 9 528=false :=
  ist_split (k:=9) (p:=528) (s:=33) (by decide) (by decide +kernel) ist_h29_1056 ist_h29_1057

theorem ist_h29_529 : istTree 29 34 9 529=false :=
  by decide +kernel

theorem ist_h29_264 : istTree 29 35 8 264=false :=
  ist_split (k:=8) (p:=264) (s:=34) (by decide) (by decide +kernel) ist_h29_528 ist_h29_529

theorem ist_h29_265 : istTree 29 35 8 265=false :=
  by decide +kernel

theorem ist_h29_132 : istTree 29 36 7 132=false :=
  ist_split (k:=7) (p:=132) (s:=35) (by decide) (by decide +kernel) ist_h29_264 ist_h29_265

theorem ist_h29_133 : istTree 29 36 7 133=false :=
  by decide +kernel

theorem ist_h29_66 : istTree 29 37 6 66=false :=
  ist_split (k:=6) (p:=66) (s:=36) (by decide) (by decide +kernel) ist_h29_132 ist_h29_133

theorem ist_h29_67 : istTree 29 37 6 67=false :=
  by decide +kernel

theorem ist_h29_33 : istTree 29 38 5 33=false :=
  ist_split (k:=5) (p:=33) (s:=37) (by decide) (by decide +kernel) ist_h29_66 ist_h29_67

theorem ist_h29_16 : istTree 29 39 4 16=false :=
  ist_split (k:=4) (p:=16) (s:=38) (by decide) (by decide +kernel) ist_h29_32 ist_h29_33

theorem ist_h29_17 : istTree 29 39 4 17=false :=
  by decide +kernel

theorem ist_h29_8 : istTree 29 40 3 8=false :=
  ist_split (k:=3) (p:=8) (s:=39) (by decide) (by decide +kernel) ist_h29_16 ist_h29_17

theorem ist_h29_9 : istTree 29 40 3 9=false :=
  by decide +kernel

theorem ist_h29_4 : istTree 29 41 2 4=false :=
  ist_split (k:=2) (p:=4) (s:=40) (by decide) (by decide +kernel) ist_h29_8 ist_h29_9

theorem ist_h29_5 : istTree 29 41 2 5=false :=
  by decide +kernel

theorem ist_h29_1536 : istTree 29 33 10 1536=false :=
  by decide +kernel

theorem ist_h29_1537 : istTree 29 33 10 1537=false :=
  by decide +kernel

theorem ist_h29_768 : istTree 29 34 9 768=false :=
  ist_split (k:=9) (p:=768) (s:=33) (by decide) (by decide +kernel) ist_h29_1536 ist_h29_1537

theorem ist_h29_769 : istTree 29 34 9 769=false :=
  by decide +kernel

theorem ist_h29_384 : istTree 29 35 8 384=false :=
  ist_split (k:=8) (p:=384) (s:=34) (by decide) (by decide +kernel) ist_h29_768 ist_h29_769

theorem ist_h29_385 : istTree 29 35 8 385=false :=
  by decide +kernel

theorem ist_h29_192 : istTree 29 36 7 192=false :=
  ist_split (k:=7) (p:=192) (s:=35) (by decide) (by decide +kernel) ist_h29_384 ist_h29_385

theorem ist_h29_193 : istTree 29 36 7 193=false :=
  by decide +kernel

theorem ist_h29_96 : istTree 29 37 6 96=false :=
  ist_split (k:=6) (p:=96) (s:=36) (by decide) (by decide +kernel) ist_h29_192 ist_h29_193

theorem ist_h29_3104 : istTree 29 32 11 3104=false :=
  by decide +kernel

theorem ist_h29_3105 : istTree 29 32 11 3105=false :=
  by decide +kernel

theorem ist_h29_1552 : istTree 29 33 10 1552=false :=
  ist_split (k:=10) (p:=1552) (s:=32) (by decide) (by decide +kernel) ist_h29_3104 ist_h29_3105

theorem ist_h29_1553 : istTree 29 33 10 1553=false :=
  by decide +kernel

theorem ist_h29_776 : istTree 29 34 9 776=false :=
  ist_split (k:=9) (p:=776) (s:=33) (by decide) (by decide +kernel) ist_h29_1552 ist_h29_1553

theorem ist_h29_777 : istTree 29 34 9 777=false :=
  by decide +kernel

theorem ist_h29_388 : istTree 29 35 8 388=false :=
  ist_split (k:=8) (p:=388) (s:=34) (by decide) (by decide +kernel) ist_h29_776 ist_h29_777

theorem ist_h29_389 : istTree 29 35 8 389=false :=
  by decide +kernel

theorem ist_h29_194 : istTree 29 36 7 194=false :=
  ist_split (k:=7) (p:=194) (s:=35) (by decide) (by decide +kernel) ist_h29_388 ist_h29_389

theorem ist_h29_390 : istTree 29 35 8 390=false :=
  by decide +kernel

theorem ist_h29_391 : istTree 29 35 8 391=false :=
  by decide +kernel

theorem ist_h29_195 : istTree 29 36 7 195=false :=
  ist_split (k:=7) (p:=195) (s:=35) (by decide) (by decide +kernel) ist_h29_390 ist_h29_391

theorem ist_h29_97 : istTree 29 37 6 97=false :=
  ist_split (k:=6) (p:=97) (s:=36) (by decide) (by decide +kernel) ist_h29_194 ist_h29_195

theorem ist_h29_48 : istTree 29 38 5 48=false :=
  ist_split (k:=5) (p:=48) (s:=37) (by decide) (by decide +kernel) ist_h29_96 ist_h29_97

theorem ist_h29_49 : istTree 29 38 5 49=false :=
  by decide +kernel

theorem ist_h29_24 : istTree 29 39 4 24=false :=
  ist_split (k:=4) (p:=24) (s:=38) (by decide) (by decide +kernel) ist_h29_48 ist_h29_49

theorem ist_h29_25 : istTree 29 39 4 25=false :=
  by decide +kernel

theorem ist_h29_12 : istTree 29 40 3 12=false :=
  ist_split (k:=3) (p:=12) (s:=39) (by decide) (by decide +kernel) ist_h29_24 ist_h29_25

theorem ist_h29_13 : istTree 29 40 3 13=false :=
  by decide +kernel

theorem ist_h29_6 : istTree 29 41 2 6=false :=
  ist_split (k:=2) (p:=6) (s:=40) (by decide) (by decide +kernel) ist_h29_12 ist_h29_13

theorem ist_h29_3584 : istTree 29 32 11 3584=false :=
  by decide +kernel

theorem ist_h29_7170 : istTree 29 31 12 7170=false :=
  by decide +kernel

theorem ist_h29_7171 : istTree 29 31 12 7171=false :=
  by decide +kernel

theorem ist_h29_3585 : istTree 29 32 11 3585=false :=
  ist_split (k:=11) (p:=3585) (s:=31) (by decide) (by decide +kernel) ist_h29_7170 ist_h29_7171

theorem ist_h29_1792 : istTree 29 33 10 1792=false :=
  ist_split (k:=10) (p:=1792) (s:=32) (by decide) (by decide +kernel) ist_h29_3584 ist_h29_3585

theorem ist_h29_1793 : istTree 29 33 10 1793=false :=
  by decide +kernel

theorem ist_h29_896 : istTree 29 34 9 896=false :=
  ist_split (k:=9) (p:=896) (s:=33) (by decide) (by decide +kernel) ist_h29_1792 ist_h29_1793

theorem ist_h29_897 : istTree 29 34 9 897=false :=
  by decide +kernel

theorem ist_h29_448 : istTree 29 35 8 448=false :=
  ist_split (k:=8) (p:=448) (s:=34) (by decide) (by decide +kernel) ist_h29_896 ist_h29_897

theorem ist_h29_449 : istTree 29 35 8 449=false :=
  by decide +kernel

theorem ist_h29_224 : istTree 29 36 7 224=false :=
  ist_split (k:=7) (p:=224) (s:=35) (by decide) (by decide +kernel) ist_h29_448 ist_h29_449

theorem ist_h29_225 : istTree 29 36 7 225=false :=
  by decide +kernel

theorem ist_h29_112 : istTree 29 37 6 112=false :=
  ist_split (k:=6) (p:=112) (s:=36) (by decide) (by decide +kernel) ist_h29_224 ist_h29_225

theorem ist_h29_113 : istTree 29 37 6 113=false :=
  by decide +kernel

theorem ist_h29_56 : istTree 29 38 5 56=false :=
  ist_split (k:=5) (p:=56) (s:=37) (by decide) (by decide +kernel) ist_h29_112 ist_h29_113

theorem ist_h29_57 : istTree 29 38 5 57=false :=
  by decide +kernel

theorem ist_h29_28 : istTree 29 39 4 28=false :=
  ist_split (k:=4) (p:=28) (s:=38) (by decide) (by decide +kernel) ist_h29_56 ist_h29_57

theorem ist_h29_29 : istTree 29 39 4 29=false :=
  by decide +kernel

theorem ist_h29_14 : istTree 29 40 3 14=false :=
  ist_split (k:=3) (p:=14) (s:=39) (by decide) (by decide +kernel) ist_h29_28 ist_h29_29

theorem ist_h29_15 : istTree 29 40 3 15=false :=
  by decide +kernel

theorem ist_h29_7 : istTree 29 41 2 7=false :=
  ist_split (k:=2) (p:=7) (s:=40) (by decide) (by decide +kernel) ist_h29_14 ist_h29_15

theorem ist_search_29 : istAll 29=true :=
  ist_all ist_h29_4 ist_h29_5 ist_h29_6 ist_h29_7

set_option maxHeartbeats 48000000

theorem ist_h41_512 : istTree 41 34 9 512=false :=
  by decide +kernel

theorem ist_h41_1026 : istTree 41 33 10 1026=false :=
  by decide +kernel

theorem ist_h41_1027 : istTree 41 33 10 1027=false :=
  by decide +kernel

theorem ist_h41_513 : istTree 41 34 9 513=false :=
  ist_split (k:=9) (p:=513) (s:=33) (by decide) (by decide +kernel) ist_h41_1026 ist_h41_1027

theorem ist_h41_256 : istTree 41 35 8 256=false :=
  ist_split (k:=8) (p:=256) (s:=34) (by decide) (by decide +kernel) ist_h41_512 ist_h41_513

theorem ist_h41_257 : istTree 41 35 8 257=false :=
  by decide +kernel

theorem ist_h41_128 : istTree 41 36 7 128=false :=
  ist_split (k:=7) (p:=128) (s:=35) (by decide) (by decide +kernel) ist_h41_256 ist_h41_257

theorem ist_h41_129 : istTree 41 36 7 129=false :=
  by decide +kernel

theorem ist_h41_64 : istTree 41 37 6 64=false :=
  ist_split (k:=6) (p:=64) (s:=36) (by decide) (by decide +kernel) ist_h41_128 ist_h41_129

theorem ist_h41_65 : istTree 41 37 6 65=false :=
  by decide +kernel

theorem ist_h41_32 : istTree 41 38 5 32=false :=
  ist_split (k:=5) (p:=32) (s:=37) (by decide) (by decide +kernel) ist_h41_64 ist_h41_65

theorem ist_h41_33 : istTree 41 38 5 33=false :=
  by decide +kernel

theorem ist_h41_16 : istTree 41 39 4 16=false :=
  ist_split (k:=4) (p:=16) (s:=38) (by decide) (by decide +kernel) ist_h41_32 ist_h41_33

theorem ist_h41_17 : istTree 41 39 4 17=false :=
  by decide +kernel

theorem ist_h41_8 : istTree 41 40 3 8=false :=
  ist_split (k:=3) (p:=8) (s:=39) (by decide) (by decide +kernel) ist_h41_16 ist_h41_17

theorem ist_h41_9 : istTree 41 40 3 9=false :=
  by decide +kernel

theorem ist_h41_4 : istTree 41 41 2 4=false :=
  ist_split (k:=2) (p:=4) (s:=40) (by decide) (by decide +kernel) ist_h41_8 ist_h41_9

theorem ist_h41_5 : istTree 41 41 2 5=false :=
  by decide +kernel

theorem ist_h41_1536 : istTree 41 33 10 1536=false :=
  by decide +kernel

theorem ist_h41_1537 : istTree 41 33 10 1537=false :=
  by decide +kernel

theorem ist_h41_768 : istTree 41 34 9 768=false :=
  ist_split (k:=9) (p:=768) (s:=33) (by decide) (by decide +kernel) ist_h41_1536 ist_h41_1537

theorem ist_h41_769 : istTree 41 34 9 769=false :=
  by decide +kernel

theorem ist_h41_384 : istTree 41 35 8 384=false :=
  ist_split (k:=8) (p:=384) (s:=34) (by decide) (by decide +kernel) ist_h41_768 ist_h41_769

theorem ist_h41_385 : istTree 41 35 8 385=false :=
  by decide +kernel

theorem ist_h41_192 : istTree 41 36 7 192=false :=
  ist_split (k:=7) (p:=192) (s:=35) (by decide) (by decide +kernel) ist_h41_384 ist_h41_385

theorem ist_h41_193 : istTree 41 36 7 193=false :=
  by decide +kernel

theorem ist_h41_96 : istTree 41 37 6 96=false :=
  ist_split (k:=6) (p:=96) (s:=36) (by decide) (by decide +kernel) ist_h41_192 ist_h41_193

theorem ist_h41_97 : istTree 41 37 6 97=false :=
  by decide +kernel

theorem ist_h41_48 : istTree 41 38 5 48=false :=
  ist_split (k:=5) (p:=48) (s:=37) (by decide) (by decide +kernel) ist_h41_96 ist_h41_97

theorem ist_h41_49 : istTree 41 38 5 49=false :=
  by decide +kernel

theorem ist_h41_24 : istTree 41 39 4 24=false :=
  ist_split (k:=4) (p:=24) (s:=38) (by decide) (by decide +kernel) ist_h41_48 ist_h41_49

theorem ist_h41_25 : istTree 41 39 4 25=false :=
  by decide +kernel

theorem ist_h41_12 : istTree 41 40 3 12=false :=
  ist_split (k:=3) (p:=12) (s:=39) (by decide) (by decide +kernel) ist_h41_24 ist_h41_25

theorem ist_h41_13 : istTree 41 40 3 13=false :=
  by decide +kernel

theorem ist_h41_6 : istTree 41 41 2 6=false :=
  ist_split (k:=2) (p:=6) (s:=40) (by decide) (by decide +kernel) ist_h41_12 ist_h41_13

theorem ist_h41_3584 : istTree 41 32 11 3584=false :=
  by decide +kernel

theorem ist_h41_3585 : istTree 41 32 11 3585=false :=
  by decide +kernel

theorem ist_h41_1792 : istTree 41 33 10 1792=false :=
  ist_split (k:=10) (p:=1792) (s:=32) (by decide) (by decide +kernel) ist_h41_3584 ist_h41_3585

theorem ist_h41_1793 : istTree 41 33 10 1793=false :=
  by decide +kernel

theorem ist_h41_896 : istTree 41 34 9 896=false :=
  ist_split (k:=9) (p:=896) (s:=33) (by decide) (by decide +kernel) ist_h41_1792 ist_h41_1793

theorem ist_h41_897 : istTree 41 34 9 897=false :=
  by decide +kernel

theorem ist_h41_448 : istTree 41 35 8 448=false :=
  ist_split (k:=8) (p:=448) (s:=34) (by decide) (by decide +kernel) ist_h41_896 ist_h41_897

theorem ist_h41_449 : istTree 41 35 8 449=false :=
  by decide +kernel

theorem ist_h41_224 : istTree 41 36 7 224=false :=
  ist_split (k:=7) (p:=224) (s:=35) (by decide) (by decide +kernel) ist_h41_448 ist_h41_449

theorem ist_h41_225 : istTree 41 36 7 225=false :=
  by decide +kernel

theorem ist_h41_112 : istTree 41 37 6 112=false :=
  ist_split (k:=6) (p:=112) (s:=36) (by decide) (by decide +kernel) ist_h41_224 ist_h41_225

theorem ist_h41_113 : istTree 41 37 6 113=false :=
  by decide +kernel

theorem ist_h41_56 : istTree 41 38 5 56=false :=
  ist_split (k:=5) (p:=56) (s:=37) (by decide) (by decide +kernel) ist_h41_112 ist_h41_113

theorem ist_h41_57 : istTree 41 38 5 57=false :=
  by decide +kernel

theorem ist_h41_28 : istTree 41 39 4 28=false :=
  ist_split (k:=4) (p:=28) (s:=38) (by decide) (by decide +kernel) ist_h41_56 ist_h41_57

theorem ist_h41_29 : istTree 41 39 4 29=false :=
  by decide +kernel

theorem ist_h41_14 : istTree 41 40 3 14=false :=
  ist_split (k:=3) (p:=14) (s:=39) (by decide) (by decide +kernel) ist_h41_28 ist_h41_29

theorem ist_h41_15 : istTree 41 40 3 15=false :=
  by decide +kernel

theorem ist_h41_7 : istTree 41 41 2 7=false :=
  ist_split (k:=2) (p:=7) (s:=40) (by decide) (by decide +kernel) ist_h41_14 ist_h41_15

theorem ist_search_41 : istAll 41=true :=
  ist_all ist_h41_4 ist_h41_5 ist_h41_6 ist_h41_7

#print axioms ist_h29_512
#print axioms ist_h29_1026
#print axioms ist_h29_2054
#print axioms ist_h29_4110
#print axioms ist_h29_4111
#print axioms ist_h29_2055
#print axioms ist_h29_1027
#print axioms ist_h29_513
#print axioms ist_h29_256
#print axioms ist_h29_257
#print axioms ist_h29_128
#print axioms ist_h29_129
#print axioms ist_h29_64
#print axioms ist_h29_65
#print axioms ist_h29_32
#print axioms ist_h29_1056
#print axioms ist_h29_1057
#print axioms ist_h29_528
#print axioms ist_h29_529
#print axioms ist_h29_264
#print axioms ist_h29_265
#print axioms ist_h29_132
#print axioms ist_h29_133
#print axioms ist_h29_66
#print axioms ist_h29_67
#print axioms ist_h29_33
#print axioms ist_h29_16
#print axioms ist_h29_17
#print axioms ist_h29_8
#print axioms ist_h29_9
#print axioms ist_h29_4
#print axioms ist_h29_5
#print axioms ist_h29_1536
#print axioms ist_h29_1537
#print axioms ist_h29_768
#print axioms ist_h29_769
#print axioms ist_h29_384
#print axioms ist_h29_385
#print axioms ist_h29_192
#print axioms ist_h29_193
#print axioms ist_h29_96
#print axioms ist_h29_3104
#print axioms ist_h29_3105
#print axioms ist_h29_1552
#print axioms ist_h29_1553
#print axioms ist_h29_776
#print axioms ist_h29_777
#print axioms ist_h29_388
#print axioms ist_h29_389
#print axioms ist_h29_194
#print axioms ist_h29_390
#print axioms ist_h29_391
#print axioms ist_h29_195
#print axioms ist_h29_97
#print axioms ist_h29_48
#print axioms ist_h29_49
#print axioms ist_h29_24
#print axioms ist_h29_25
#print axioms ist_h29_12
#print axioms ist_h29_13
#print axioms ist_h29_6
#print axioms ist_h29_3584
#print axioms ist_h29_7170
#print axioms ist_h29_7171
#print axioms ist_h29_3585
#print axioms ist_h29_1792
#print axioms ist_h29_1793
#print axioms ist_h29_896
#print axioms ist_h29_897
#print axioms ist_h29_448
#print axioms ist_h29_449
#print axioms ist_h29_224
#print axioms ist_h29_225
#print axioms ist_h29_112
#print axioms ist_h29_113
#print axioms ist_h29_56
#print axioms ist_h29_57
#print axioms ist_h29_28
#print axioms ist_h29_29
#print axioms ist_h29_14
#print axioms ist_h29_15
#print axioms ist_h29_7
#print axioms ist_search_29
#print axioms ist_h41_512
#print axioms ist_h41_1026
#print axioms ist_h41_1027
#print axioms ist_h41_513
#print axioms ist_h41_256
#print axioms ist_h41_257
#print axioms ist_h41_128
#print axioms ist_h41_129
#print axioms ist_h41_64
#print axioms ist_h41_65
#print axioms ist_h41_32
#print axioms ist_h41_33
#print axioms ist_h41_16
#print axioms ist_h41_17
#print axioms ist_h41_8
#print axioms ist_h41_9
#print axioms ist_h41_4
#print axioms ist_h41_5
#print axioms ist_h41_1536
#print axioms ist_h41_1537
#print axioms ist_h41_768
#print axioms ist_h41_769
#print axioms ist_h41_384
#print axioms ist_h41_385
#print axioms ist_h41_192
#print axioms ist_h41_193
#print axioms ist_h41_96
#print axioms ist_h41_97
#print axioms ist_h41_48
#print axioms ist_h41_49
#print axioms ist_h41_24
#print axioms ist_h41_25
#print axioms ist_h41_12
#print axioms ist_h41_13
#print axioms ist_h41_6
#print axioms ist_h41_3584
#print axioms ist_h41_3585
#print axioms ist_h41_1792
#print axioms ist_h41_1793
#print axioms ist_h41_896
#print axioms ist_h41_897
#print axioms ist_h41_448
#print axioms ist_h41_449
#print axioms ist_h41_224
#print axioms ist_h41_225
#print axioms ist_h41_112
#print axioms ist_h41_113
#print axioms ist_h41_56
#print axioms ist_h41_57
#print axioms ist_h41_28
#print axioms ist_h41_29
#print axioms ist_h41_14
#print axioms ist_h41_15
#print axioms ist_h41_7
#print axioms ist_search_41

end FiveSeedForest
