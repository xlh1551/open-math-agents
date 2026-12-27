import IsatisTree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 48000000

theorem ist_h1_8192 : istTree 1 30 13 8192=false :=
  by decide +kernel

theorem ist_h1_16386 : istTree 1 29 14 16386=false :=
  by decide +kernel

theorem ist_h1_16387 : istTree 1 29 14 16387=false :=
  by decide +kernel

theorem ist_h1_8193 : istTree 1 30 13 8193=false :=
  ist_split (k:=13) (p:=8193) (s:=29) (by decide) (by decide +kernel) ist_h1_16386 ist_h1_16387

theorem ist_h1_4096 : istTree 1 31 12 4096=false :=
  ist_split (k:=12) (p:=4096) (s:=30) (by decide) (by decide +kernel) ist_h1_8192 ist_h1_8193

theorem ist_h1_4097 : istTree 1 31 12 4097=false :=
  by decide +kernel

theorem ist_h1_2048 : istTree 1 32 11 2048=false :=
  ist_split (k:=11) (p:=2048) (s:=31) (by decide) (by decide +kernel) ist_h1_4096 ist_h1_4097

theorem ist_h1_2049 : istTree 1 32 11 2049=false :=
  by decide +kernel

theorem ist_h1_1024 : istTree 1 33 10 1024=false :=
  ist_split (k:=10) (p:=1024) (s:=32) (by decide) (by decide +kernel) ist_h1_2048 ist_h1_2049

theorem ist_h1_1025 : istTree 1 33 10 1025=false :=
  by decide +kernel

theorem ist_h1_512 : istTree 1 34 9 512=false :=
  ist_split (k:=9) (p:=512) (s:=33) (by decide) (by decide +kernel) ist_h1_1024 ist_h1_1025

theorem ist_h1_513 : istTree 1 34 9 513=false :=
  by decide +kernel

theorem ist_h1_256 : istTree 1 35 8 256=false :=
  ist_split (k:=8) (p:=256) (s:=34) (by decide) (by decide +kernel) ist_h1_512 ist_h1_513

theorem ist_h1_257 : istTree 1 35 8 257=false :=
  by decide +kernel

theorem ist_h1_128 : istTree 1 36 7 128=false :=
  ist_split (k:=7) (p:=128) (s:=35) (by decide) (by decide +kernel) ist_h1_256 ist_h1_257

theorem ist_h1_129 : istTree 1 36 7 129=false :=
  by decide +kernel

theorem ist_h1_64 : istTree 1 37 6 64=false :=
  ist_split (k:=6) (p:=64) (s:=36) (by decide) (by decide +kernel) ist_h1_128 ist_h1_129

theorem ist_h1_65 : istTree 1 37 6 65=false :=
  by decide +kernel

theorem ist_h1_32 : istTree 1 38 5 32=false :=
  ist_split (k:=5) (p:=32) (s:=37) (by decide) (by decide +kernel) ist_h1_64 ist_h1_65

theorem ist_h1_33 : istTree 1 38 5 33=false :=
  by decide +kernel

theorem ist_h1_16 : istTree 1 39 4 16=false :=
  ist_split (k:=4) (p:=16) (s:=38) (by decide) (by decide +kernel) ist_h1_32 ist_h1_33

theorem ist_h1_17 : istTree 1 39 4 17=false :=
  by decide +kernel

theorem ist_h1_8 : istTree 1 40 3 8=false :=
  ist_split (k:=3) (p:=8) (s:=39) (by decide) (by decide +kernel) ist_h1_16 ist_h1_17

theorem ist_h1_9 : istTree 1 40 3 9=false :=
  by decide +kernel

theorem ist_h1_4 : istTree 1 41 2 4=false :=
  ist_split (k:=2) (p:=4) (s:=40) (by decide) (by decide +kernel) ist_h1_8 ist_h1_9

theorem ist_h1_5 : istTree 1 41 2 5=false :=
  by decide +kernel

theorem ist_h1_6 : istTree 1 41 2 6=false :=
  by decide +kernel

theorem ist_h1_14 : istTree 1 40 3 14=false :=
  by decide +kernel

theorem ist_h1_30 : istTree 1 39 4 30=false :=
  by decide +kernel

theorem ist_h1_62 : istTree 1 38 5 62=false :=
  by decide +kernel

theorem ist_h1_126 : istTree 1 37 6 126=false :=
  by decide +kernel

theorem ist_h1_254 : istTree 1 36 7 254=false :=
  by decide +kernel

theorem ist_h1_510 : istTree 1 35 8 510=false :=
  by decide +kernel

theorem ist_h1_1022 : istTree 1 34 9 1022=false :=
  by decide +kernel

theorem ist_h1_2046 : istTree 1 33 10 2046=false :=
  by decide +kernel

theorem ist_h1_2047 : istTree 1 33 10 2047=false :=
  by decide +kernel

theorem ist_h1_1023 : istTree 1 34 9 1023=false :=
  ist_split (k:=9) (p:=1023) (s:=33) (by decide) (by decide +kernel) ist_h1_2046 ist_h1_2047

theorem ist_h1_511 : istTree 1 35 8 511=false :=
  ist_split (k:=8) (p:=511) (s:=34) (by decide) (by decide +kernel) ist_h1_1022 ist_h1_1023

theorem ist_h1_255 : istTree 1 36 7 255=false :=
  ist_split (k:=7) (p:=255) (s:=35) (by decide) (by decide +kernel) ist_h1_510 ist_h1_511

theorem ist_h1_127 : istTree 1 37 6 127=false :=
  ist_split (k:=6) (p:=127) (s:=36) (by decide) (by decide +kernel) ist_h1_254 ist_h1_255

theorem ist_h1_63 : istTree 1 38 5 63=false :=
  ist_split (k:=5) (p:=63) (s:=37) (by decide) (by decide +kernel) ist_h1_126 ist_h1_127

theorem ist_h1_31 : istTree 1 39 4 31=false :=
  ist_split (k:=4) (p:=31) (s:=38) (by decide) (by decide +kernel) ist_h1_62 ist_h1_63

theorem ist_h1_15 : istTree 1 40 3 15=false :=
  ist_split (k:=3) (p:=15) (s:=39) (by decide) (by decide +kernel) ist_h1_30 ist_h1_31

theorem ist_h1_7 : istTree 1 41 2 7=false :=
  ist_split (k:=2) (p:=7) (s:=40) (by decide) (by decide +kernel) ist_h1_14 ist_h1_15

theorem ist_search_1 : istAll 1=true :=
  ist_all ist_h1_4 ist_h1_5 ist_h1_6 ist_h1_7

set_option maxHeartbeats 48000000

theorem ist_h37_8192 : istTree 37 30 13 8192=false :=
  by decide +kernel

theorem ist_h37_8193 : istTree 37 30 13 8193=false :=
  by decide +kernel

theorem ist_h37_4096 : istTree 37 31 12 4096=false :=
  ist_split (k:=12) (p:=4096) (s:=30) (by decide) (by decide +kernel) ist_h37_8192 ist_h37_8193

theorem ist_h37_4097 : istTree 37 31 12 4097=false :=
  by decide +kernel

theorem ist_h37_2048 : istTree 37 32 11 2048=false :=
  ist_split (k:=11) (p:=2048) (s:=31) (by decide) (by decide +kernel) ist_h37_4096 ist_h37_4097

theorem ist_h37_2049 : istTree 37 32 11 2049=false :=
  by decide +kernel

theorem ist_h37_1024 : istTree 37 33 10 1024=false :=
  ist_split (k:=10) (p:=1024) (s:=32) (by decide) (by decide +kernel) ist_h37_2048 ist_h37_2049

theorem ist_h37_1025 : istTree 37 33 10 1025=false :=
  by decide +kernel

theorem ist_h37_512 : istTree 37 34 9 512=false :=
  ist_split (k:=9) (p:=512) (s:=33) (by decide) (by decide +kernel) ist_h37_1024 ist_h37_1025

theorem ist_h37_513 : istTree 37 34 9 513=false :=
  by decide +kernel

theorem ist_h37_256 : istTree 37 35 8 256=false :=
  ist_split (k:=8) (p:=256) (s:=34) (by decide) (by decide +kernel) ist_h37_512 ist_h37_513

theorem ist_h37_257 : istTree 37 35 8 257=false :=
  by decide +kernel

theorem ist_h37_128 : istTree 37 36 7 128=false :=
  ist_split (k:=7) (p:=128) (s:=35) (by decide) (by decide +kernel) ist_h37_256 ist_h37_257

theorem ist_h37_129 : istTree 37 36 7 129=false :=
  by decide +kernel

theorem ist_h37_64 : istTree 37 37 6 64=false :=
  ist_split (k:=6) (p:=64) (s:=36) (by decide) (by decide +kernel) ist_h37_128 ist_h37_129

theorem ist_h37_65 : istTree 37 37 6 65=false :=
  by decide +kernel

theorem ist_h37_32 : istTree 37 38 5 32=false :=
  ist_split (k:=5) (p:=32) (s:=37) (by decide) (by decide +kernel) ist_h37_64 ist_h37_65

theorem ist_h37_66 : istTree 37 37 6 66=false :=
  by decide +kernel

theorem ist_h37_2144 : istTree 37 32 11 2144=false :=
  by decide +kernel

theorem ist_h37_2145 : istTree 37 32 11 2145=false :=
  by decide +kernel

theorem ist_h37_1072 : istTree 37 33 10 1072=false :=
  ist_split (k:=10) (p:=1072) (s:=32) (by decide) (by decide +kernel) ist_h37_2144 ist_h37_2145

theorem ist_h37_1073 : istTree 37 33 10 1073=false :=
  by decide +kernel

theorem ist_h37_536 : istTree 37 34 9 536=false :=
  ist_split (k:=9) (p:=536) (s:=33) (by decide) (by decide +kernel) ist_h37_1072 ist_h37_1073

theorem ist_h37_537 : istTree 37 34 9 537=false :=
  by decide +kernel

theorem ist_h37_268 : istTree 37 35 8 268=false :=
  ist_split (k:=8) (p:=268) (s:=34) (by decide) (by decide +kernel) ist_h37_536 ist_h37_537

theorem ist_h37_269 : istTree 37 35 8 269=false :=
  by decide +kernel

theorem ist_h37_134 : istTree 37 36 7 134=false :=
  ist_split (k:=7) (p:=134) (s:=35) (by decide) (by decide +kernel) ist_h37_268 ist_h37_269

theorem ist_h37_135 : istTree 37 36 7 135=false :=
  by decide +kernel

theorem ist_h37_67 : istTree 37 37 6 67=false :=
  ist_split (k:=6) (p:=67) (s:=36) (by decide) (by decide +kernel) ist_h37_134 ist_h37_135

theorem ist_h37_33 : istTree 37 38 5 33=false :=
  ist_split (k:=5) (p:=33) (s:=37) (by decide) (by decide +kernel) ist_h37_66 ist_h37_67

theorem ist_h37_16 : istTree 37 39 4 16=false :=
  ist_split (k:=4) (p:=16) (s:=38) (by decide) (by decide +kernel) ist_h37_32 ist_h37_33

theorem ist_h37_17 : istTree 37 39 4 17=false :=
  by decide +kernel

theorem ist_h37_8 : istTree 37 40 3 8=false :=
  ist_split (k:=3) (p:=8) (s:=39) (by decide) (by decide +kernel) ist_h37_16 ist_h37_17

theorem ist_h37_9 : istTree 37 40 3 9=false :=
  by decide +kernel

theorem ist_h37_4 : istTree 37 41 2 4=false :=
  ist_split (k:=2) (p:=4) (s:=40) (by decide) (by decide +kernel) ist_h37_8 ist_h37_9

theorem ist_h37_5 : istTree 37 41 2 5=false :=
  by decide +kernel

theorem ist_h37_6 : istTree 37 41 2 6=false :=
  by decide +kernel

theorem ist_h37_14 : istTree 37 40 3 14=false :=
  by decide +kernel

theorem ist_h37_480 : istTree 37 35 8 480=false :=
  by decide +kernel

theorem ist_h37_481 : istTree 37 35 8 481=false :=
  by decide +kernel

theorem ist_h37_240 : istTree 37 36 7 240=false :=
  ist_split (k:=7) (p:=240) (s:=35) (by decide) (by decide +kernel) ist_h37_480 ist_h37_481

theorem ist_h37_241 : istTree 37 36 7 241=false :=
  by decide +kernel

theorem ist_h37_120 : istTree 37 37 6 120=false :=
  ist_split (k:=6) (p:=120) (s:=36) (by decide) (by decide +kernel) ist_h37_240 ist_h37_241

theorem ist_h37_121 : istTree 37 37 6 121=false :=
  by decide +kernel

theorem ist_h37_60 : istTree 37 38 5 60=false :=
  ist_split (k:=5) (p:=60) (s:=37) (by decide) (by decide +kernel) ist_h37_120 ist_h37_121

theorem ist_h37_61 : istTree 37 38 5 61=false :=
  by decide +kernel

theorem ist_h37_30 : istTree 37 39 4 30=false :=
  ist_split (k:=4) (p:=30) (s:=38) (by decide) (by decide +kernel) ist_h37_60 ist_h37_61

theorem ist_h37_62 : istTree 37 38 5 62=false :=
  by decide +kernel

theorem ist_h37_126 : istTree 37 37 6 126=false :=
  by decide +kernel

theorem ist_h37_4064 : istTree 37 32 11 4064=false :=
  by decide +kernel

theorem ist_h37_4065 : istTree 37 32 11 4065=false :=
  by decide +kernel

theorem ist_h37_2032 : istTree 37 33 10 2032=false :=
  ist_split (k:=10) (p:=2032) (s:=32) (by decide) (by decide +kernel) ist_h37_4064 ist_h37_4065

theorem ist_h37_2033 : istTree 37 33 10 2033=false :=
  by decide +kernel

theorem ist_h37_1016 : istTree 37 34 9 1016=false :=
  ist_split (k:=9) (p:=1016) (s:=33) (by decide) (by decide +kernel) ist_h37_2032 ist_h37_2033

theorem ist_h37_1017 : istTree 37 34 9 1017=false :=
  by decide +kernel

theorem ist_h37_508 : istTree 37 35 8 508=false :=
  ist_split (k:=8) (p:=508) (s:=34) (by decide) (by decide +kernel) ist_h37_1016 ist_h37_1017

theorem ist_h37_509 : istTree 37 35 8 509=false :=
  by decide +kernel

theorem ist_h37_254 : istTree 37 36 7 254=false :=
  ist_split (k:=7) (p:=254) (s:=35) (by decide) (by decide +kernel) ist_h37_508 ist_h37_509

theorem ist_h37_8160 : istTree 37 31 12 8160=false :=
  by decide +kernel

theorem ist_h37_16322 : istTree 37 30 13 16322=false :=
  by decide +kernel

theorem ist_h37_16323 : istTree 37 30 13 16323=false :=
  by decide +kernel

theorem ist_h37_8161 : istTree 37 31 12 8161=false :=
  ist_split (k:=12) (p:=8161) (s:=30) (by decide) (by decide +kernel) ist_h37_16322 ist_h37_16323

theorem ist_h37_4080 : istTree 37 32 11 4080=false :=
  ist_split (k:=11) (p:=4080) (s:=31) (by decide) (by decide +kernel) ist_h37_8160 ist_h37_8161

theorem ist_h37_4081 : istTree 37 32 11 4081=false :=
  by decide +kernel

theorem ist_h37_2040 : istTree 37 33 10 2040=false :=
  ist_split (k:=10) (p:=2040) (s:=32) (by decide) (by decide +kernel) ist_h37_4080 ist_h37_4081

theorem ist_h37_2041 : istTree 37 33 10 2041=false :=
  by decide +kernel

theorem ist_h37_1020 : istTree 37 34 9 1020=false :=
  ist_split (k:=9) (p:=1020) (s:=33) (by decide) (by decide +kernel) ist_h37_2040 ist_h37_2041

theorem ist_h37_1021 : istTree 37 34 9 1021=false :=
  by decide +kernel

theorem ist_h37_510 : istTree 37 35 8 510=false :=
  ist_split (k:=8) (p:=510) (s:=34) (by decide) (by decide +kernel) ist_h37_1020 ist_h37_1021

theorem ist_h37_1022 : istTree 37 34 9 1022=false :=
  by decide +kernel

theorem ist_h37_1023 : istTree 37 34 9 1023=false :=
  by decide +kernel

theorem ist_h37_511 : istTree 37 35 8 511=false :=
  ist_split (k:=8) (p:=511) (s:=34) (by decide) (by decide +kernel) ist_h37_1022 ist_h37_1023

theorem ist_h37_255 : istTree 37 36 7 255=false :=
  ist_split (k:=7) (p:=255) (s:=35) (by decide) (by decide +kernel) ist_h37_510 ist_h37_511

theorem ist_h37_127 : istTree 37 37 6 127=false :=
  ist_split (k:=6) (p:=127) (s:=36) (by decide) (by decide +kernel) ist_h37_254 ist_h37_255

theorem ist_h37_63 : istTree 37 38 5 63=false :=
  ist_split (k:=5) (p:=63) (s:=37) (by decide) (by decide +kernel) ist_h37_126 ist_h37_127

theorem ist_h37_31 : istTree 37 39 4 31=false :=
  ist_split (k:=4) (p:=31) (s:=38) (by decide) (by decide +kernel) ist_h37_62 ist_h37_63

theorem ist_h37_15 : istTree 37 40 3 15=false :=
  ist_split (k:=3) (p:=15) (s:=39) (by decide) (by decide +kernel) ist_h37_30 ist_h37_31

theorem ist_h37_7 : istTree 37 41 2 7=false :=
  ist_split (k:=2) (p:=7) (s:=40) (by decide) (by decide +kernel) ist_h37_14 ist_h37_15

theorem ist_search_37 : istAll 37=true :=
  ist_all ist_h37_4 ist_h37_5 ist_h37_6 ist_h37_7

#print axioms ist_h1_8192
#print axioms ist_h1_16386
#print axioms ist_h1_16387
#print axioms ist_h1_8193
#print axioms ist_h1_4096
#print axioms ist_h1_4097
#print axioms ist_h1_2048
#print axioms ist_h1_2049
#print axioms ist_h1_1024
#print axioms ist_h1_1025
#print axioms ist_h1_512
#print axioms ist_h1_513
#print axioms ist_h1_256
#print axioms ist_h1_257
#print axioms ist_h1_128
#print axioms ist_h1_129
#print axioms ist_h1_64
#print axioms ist_h1_65
#print axioms ist_h1_32
#print axioms ist_h1_33
#print axioms ist_h1_16
#print axioms ist_h1_17
#print axioms ist_h1_8
#print axioms ist_h1_9
#print axioms ist_h1_4
#print axioms ist_h1_5
#print axioms ist_h1_6
#print axioms ist_h1_14
#print axioms ist_h1_30
#print axioms ist_h1_62
#print axioms ist_h1_126
#print axioms ist_h1_254
#print axioms ist_h1_510
#print axioms ist_h1_1022
#print axioms ist_h1_2046
#print axioms ist_h1_2047
#print axioms ist_h1_1023
#print axioms ist_h1_511
#print axioms ist_h1_255
#print axioms ist_h1_127
#print axioms ist_h1_63
#print axioms ist_h1_31
#print axioms ist_h1_15
#print axioms ist_h1_7
#print axioms ist_search_1
#print axioms ist_h37_8192
#print axioms ist_h37_8193
#print axioms ist_h37_4096
#print axioms ist_h37_4097
#print axioms ist_h37_2048
#print axioms ist_h37_2049
#print axioms ist_h37_1024
#print axioms ist_h37_1025
#print axioms ist_h37_512
#print axioms ist_h37_513
#print axioms ist_h37_256
#print axioms ist_h37_257
#print axioms ist_h37_128
#print axioms ist_h37_129
#print axioms ist_h37_64
#print axioms ist_h37_65
#print axioms ist_h37_32
#print axioms ist_h37_66
#print axioms ist_h37_2144
#print axioms ist_h37_2145
#print axioms ist_h37_1072
#print axioms ist_h37_1073
#print axioms ist_h37_536
#print axioms ist_h37_537
#print axioms ist_h37_268
#print axioms ist_h37_269
#print axioms ist_h37_134
#print axioms ist_h37_135
#print axioms ist_h37_67
#print axioms ist_h37_33
#print axioms ist_h37_16
#print axioms ist_h37_17
#print axioms ist_h37_8
#print axioms ist_h37_9
#print axioms ist_h37_4
#print axioms ist_h37_5
#print axioms ist_h37_6
#print axioms ist_h37_14
#print axioms ist_h37_480
#print axioms ist_h37_481
#print axioms ist_h37_240
#print axioms ist_h37_241
#print axioms ist_h37_120
#print axioms ist_h37_121
#print axioms ist_h37_60
#print axioms ist_h37_61
#print axioms ist_h37_30
#print axioms ist_h37_62
#print axioms ist_h37_126
#print axioms ist_h37_4064
#print axioms ist_h37_4065
#print axioms ist_h37_2032
#print axioms ist_h37_2033
#print axioms ist_h37_1016
#print axioms ist_h37_1017
#print axioms ist_h37_508
#print axioms ist_h37_509
#print axioms ist_h37_254
#print axioms ist_h37_8160
#print axioms ist_h37_16322
#print axioms ist_h37_16323
#print axioms ist_h37_8161
#print axioms ist_h37_4080
#print axioms ist_h37_4081
#print axioms ist_h37_2040
#print axioms ist_h37_2041
#print axioms ist_h37_1020
#print axioms ist_h37_1021
#print axioms ist_h37_510
#print axioms ist_h37_1022
#print axioms ist_h37_1023
#print axioms ist_h37_511
#print axioms ist_h37_255
#print axioms ist_h37_127
#print axioms ist_h37_63
#print axioms ist_h37_31
#print axioms ist_h37_15
#print axioms ist_h37_7
#print axioms ist_search_37

end FiveSeedForest
