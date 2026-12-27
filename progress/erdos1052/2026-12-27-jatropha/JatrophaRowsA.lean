import JatrophaTree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 48000000

theorem jtr_h13_131072 : jtrTree 13 34 17 131072=false :=
  by decide +kernel

theorem jtr_h13_131073 : jtrTree 13 34 17 131073=false :=
  by decide +kernel

theorem jtr_h13_65536 : jtrTree 13 35 16 65536=false :=
  jtr_split (k:=16) (p:=65536) (s:=34) (by decide) (by decide +kernel) jtr_h13_131072 jtr_h13_131073

theorem jtr_h13_65537 : jtrTree 13 35 16 65537=false :=
  by decide +kernel

theorem jtr_h13_32768 : jtrTree 13 36 15 32768=false :=
  jtr_split (k:=15) (p:=32768) (s:=35) (by decide) (by decide +kernel) jtr_h13_65536 jtr_h13_65537

theorem jtr_h13_32769 : jtrTree 13 36 15 32769=false :=
  by decide +kernel

theorem jtr_h13_16384 : jtrTree 13 37 14 16384=false :=
  jtr_split (k:=14) (p:=16384) (s:=36) (by decide) (by decide +kernel) jtr_h13_32768 jtr_h13_32769

theorem jtr_h13_16385 : jtrTree 13 37 14 16385=false :=
  by decide +kernel

theorem jtr_h13_8192 : jtrTree 13 38 13 8192=false :=
  jtr_split (k:=13) (p:=8192) (s:=37) (by decide) (by decide +kernel) jtr_h13_16384 jtr_h13_16385

theorem jtr_h13_8193 : jtrTree 13 38 13 8193=false :=
  by decide +kernel

theorem jtr_h13_4096 : jtrTree 13 39 12 4096=false :=
  jtr_split (k:=12) (p:=4096) (s:=38) (by decide) (by decide +kernel) jtr_h13_8192 jtr_h13_8193

theorem jtr_h13_4097 : jtrTree 13 39 12 4097=false :=
  by decide +kernel

theorem jtr_h13_2048 : jtrTree 13 40 11 2048=false :=
  jtr_split (k:=11) (p:=2048) (s:=39) (by decide) (by decide +kernel) jtr_h13_4096 jtr_h13_4097

theorem jtr_h13_2049 : jtrTree 13 40 11 2049=false :=
  by decide +kernel

theorem jtr_h13_1024 : jtrTree 13 41 10 1024=false :=
  jtr_split (k:=10) (p:=1024) (s:=40) (by decide) (by decide +kernel) jtr_h13_2048 jtr_h13_2049

theorem jtr_h13_1025 : jtrTree 13 41 10 1025=false :=
  by decide +kernel

theorem jtr_h13_512 : jtrTree 13 42 9 512=false :=
  jtr_split (k:=9) (p:=512) (s:=41) (by decide) (by decide +kernel) jtr_h13_1024 jtr_h13_1025

theorem jtr_h13_513 : jtrTree 13 42 9 513=false :=
  by decide +kernel

theorem jtr_h13_256 : jtrTree 13 43 8 256=false :=
  jtr_split (k:=8) (p:=256) (s:=42) (by decide) (by decide +kernel) jtr_h13_512 jtr_h13_513

theorem jtr_h13_257 : jtrTree 13 43 8 257=false :=
  by decide +kernel

theorem jtr_h13_128 : jtrTree 13 44 7 128=false :=
  jtr_split (k:=7) (p:=128) (s:=43) (by decide) (by decide +kernel) jtr_h13_256 jtr_h13_257

theorem jtr_h13_129 : jtrTree 13 44 7 129=false :=
  by decide +kernel

theorem jtr_h13_64 : jtrTree 13 45 6 64=false :=
  jtr_split (k:=6) (p:=64) (s:=44) (by decide) (by decide +kernel) jtr_h13_128 jtr_h13_129

theorem jtr_h13_65 : jtrTree 13 45 6 65=false :=
  by decide +kernel

theorem jtr_h13_32 : jtrTree 13 46 5 32=false :=
  jtr_split (k:=5) (p:=32) (s:=45) (by decide) (by decide +kernel) jtr_h13_64 jtr_h13_65

theorem jtr_h13_1056 : jtrTree 13 41 10 1056=false :=
  by decide +kernel

theorem jtr_h13_33824 : jtrTree 13 36 15 33824=false :=
  by decide +kernel

theorem jtr_h13_33825 : jtrTree 13 36 15 33825=false :=
  by decide +kernel

theorem jtr_h13_16912 : jtrTree 13 37 14 16912=false :=
  jtr_split (k:=14) (p:=16912) (s:=36) (by decide) (by decide +kernel) jtr_h13_33824 jtr_h13_33825

theorem jtr_h13_16913 : jtrTree 13 37 14 16913=false :=
  by decide +kernel

theorem jtr_h13_8456 : jtrTree 13 38 13 8456=false :=
  jtr_split (k:=13) (p:=8456) (s:=37) (by decide) (by decide +kernel) jtr_h13_16912 jtr_h13_16913

theorem jtr_h13_8457 : jtrTree 13 38 13 8457=false :=
  by decide +kernel

theorem jtr_h13_4228 : jtrTree 13 39 12 4228=false :=
  jtr_split (k:=12) (p:=4228) (s:=38) (by decide) (by decide +kernel) jtr_h13_8456 jtr_h13_8457

theorem jtr_h13_4229 : jtrTree 13 39 12 4229=false :=
  by decide +kernel

theorem jtr_h13_2114 : jtrTree 13 40 11 2114=false :=
  jtr_split (k:=11) (p:=2114) (s:=39) (by decide) (by decide +kernel) jtr_h13_4228 jtr_h13_4229

theorem jtr_h13_2115 : jtrTree 13 40 11 2115=false :=
  by decide +kernel

theorem jtr_h13_1057 : jtrTree 13 41 10 1057=false :=
  jtr_split (k:=10) (p:=1057) (s:=40) (by decide) (by decide +kernel) jtr_h13_2114 jtr_h13_2115

theorem jtr_h13_528 : jtrTree 13 42 9 528=false :=
  jtr_split (k:=9) (p:=528) (s:=41) (by decide) (by decide +kernel) jtr_h13_1056 jtr_h13_1057

theorem jtr_h13_529 : jtrTree 13 42 9 529=false :=
  by decide +kernel

theorem jtr_h13_264 : jtrTree 13 43 8 264=false :=
  jtr_split (k:=8) (p:=264) (s:=42) (by decide) (by decide +kernel) jtr_h13_528 jtr_h13_529

theorem jtr_h13_265 : jtrTree 13 43 8 265=false :=
  by decide +kernel

theorem jtr_h13_132 : jtrTree 13 44 7 132=false :=
  jtr_split (k:=7) (p:=132) (s:=43) (by decide) (by decide +kernel) jtr_h13_264 jtr_h13_265

theorem jtr_h13_133 : jtrTree 13 44 7 133=false :=
  by decide +kernel

theorem jtr_h13_66 : jtrTree 13 45 6 66=false :=
  jtr_split (k:=6) (p:=66) (s:=44) (by decide) (by decide +kernel) jtr_h13_132 jtr_h13_133

theorem jtr_h13_34304 : jtrTree 13 36 15 34304=false :=
  by decide +kernel

theorem jtr_h13_34305 : jtrTree 13 36 15 34305=false :=
  by decide +kernel

theorem jtr_h13_17152 : jtrTree 13 37 14 17152=false :=
  jtr_split (k:=14) (p:=17152) (s:=36) (by decide) (by decide +kernel) jtr_h13_34304 jtr_h13_34305

theorem jtr_h13_17153 : jtrTree 13 37 14 17153=false :=
  by decide +kernel

theorem jtr_h13_8576 : jtrTree 13 38 13 8576=false :=
  jtr_split (k:=13) (p:=8576) (s:=37) (by decide) (by decide +kernel) jtr_h13_17152 jtr_h13_17153

theorem jtr_h13_8577 : jtrTree 13 38 13 8577=false :=
  by decide +kernel

theorem jtr_h13_4288 : jtrTree 13 39 12 4288=false :=
  jtr_split (k:=12) (p:=4288) (s:=38) (by decide) (by decide +kernel) jtr_h13_8576 jtr_h13_8577

theorem jtr_h13_4289 : jtrTree 13 39 12 4289=false :=
  by decide +kernel

theorem jtr_h13_2144 : jtrTree 13 40 11 2144=false :=
  jtr_split (k:=11) (p:=2144) (s:=39) (by decide) (by decide +kernel) jtr_h13_4288 jtr_h13_4289

theorem jtr_h13_68640 : jtrTree 13 35 16 68640=false :=
  by decide +kernel

theorem jtr_h13_68641 : jtrTree 13 35 16 68641=false :=
  by decide +kernel

theorem jtr_h13_34320 : jtrTree 13 36 15 34320=false :=
  jtr_split (k:=15) (p:=34320) (s:=35) (by decide) (by decide +kernel) jtr_h13_68640 jtr_h13_68641

theorem jtr_h13_34321 : jtrTree 13 36 15 34321=false :=
  by decide +kernel

theorem jtr_h13_17160 : jtrTree 13 37 14 17160=false :=
  jtr_split (k:=14) (p:=17160) (s:=36) (by decide) (by decide +kernel) jtr_h13_34320 jtr_h13_34321

theorem jtr_h13_17161 : jtrTree 13 37 14 17161=false :=
  by decide +kernel

theorem jtr_h13_8580 : jtrTree 13 38 13 8580=false :=
  jtr_split (k:=13) (p:=8580) (s:=37) (by decide) (by decide +kernel) jtr_h13_17160 jtr_h13_17161

theorem jtr_h13_8581 : jtrTree 13 38 13 8581=false :=
  by decide +kernel

theorem jtr_h13_4290 : jtrTree 13 39 12 4290=false :=
  jtr_split (k:=12) (p:=4290) (s:=38) (by decide) (by decide +kernel) jtr_h13_8580 jtr_h13_8581

theorem jtr_h13_4291 : jtrTree 13 39 12 4291=false :=
  by decide +kernel

theorem jtr_h13_2145 : jtrTree 13 40 11 2145=false :=
  jtr_split (k:=11) (p:=2145) (s:=39) (by decide) (by decide +kernel) jtr_h13_4290 jtr_h13_4291

theorem jtr_h13_1072 : jtrTree 13 41 10 1072=false :=
  jtr_split (k:=10) (p:=1072) (s:=40) (by decide) (by decide +kernel) jtr_h13_2144 jtr_h13_2145

theorem jtr_h13_1073 : jtrTree 13 41 10 1073=false :=
  by decide +kernel

theorem jtr_h13_536 : jtrTree 13 42 9 536=false :=
  jtr_split (k:=9) (p:=536) (s:=41) (by decide) (by decide +kernel) jtr_h13_1072 jtr_h13_1073

theorem jtr_h13_537 : jtrTree 13 42 9 537=false :=
  by decide +kernel

theorem jtr_h13_268 : jtrTree 13 43 8 268=false :=
  jtr_split (k:=8) (p:=268) (s:=42) (by decide) (by decide +kernel) jtr_h13_536 jtr_h13_537

theorem jtr_h13_269 : jtrTree 13 43 8 269=false :=
  by decide +kernel

theorem jtr_h13_134 : jtrTree 13 44 7 134=false :=
  jtr_split (k:=7) (p:=134) (s:=43) (by decide) (by decide +kernel) jtr_h13_268 jtr_h13_269

theorem jtr_h13_270 : jtrTree 13 43 8 270=false :=
  by decide +kernel

theorem jtr_h13_271 : jtrTree 13 43 8 271=false :=
  by decide +kernel

theorem jtr_h13_135 : jtrTree 13 44 7 135=false :=
  jtr_split (k:=7) (p:=135) (s:=43) (by decide) (by decide +kernel) jtr_h13_270 jtr_h13_271

theorem jtr_h13_67 : jtrTree 13 45 6 67=false :=
  jtr_split (k:=6) (p:=67) (s:=44) (by decide) (by decide +kernel) jtr_h13_134 jtr_h13_135

theorem jtr_h13_33 : jtrTree 13 46 5 33=false :=
  jtr_split (k:=5) (p:=33) (s:=45) (by decide) (by decide +kernel) jtr_h13_66 jtr_h13_67

theorem jtr_h13_16 : jtrTree 13 47 4 16=false :=
  jtr_split (k:=4) (p:=16) (s:=46) (by decide) (by decide +kernel) jtr_h13_32 jtr_h13_33

theorem jtr_h13_17 : jtrTree 13 47 4 17=false :=
  by decide +kernel

theorem jtr_h13_8 : jtrTree 13 48 3 8=false :=
  jtr_split (k:=3) (p:=8) (s:=47) (by decide) (by decide +kernel) jtr_h13_16 jtr_h13_17

theorem jtr_h13_9 : jtrTree 13 48 3 9=false :=
  by decide +kernel

theorem jtr_h13_4 : jtrTree 13 49 2 4=false :=
  jtr_split (k:=2) (p:=4) (s:=48) (by decide) (by decide +kernel) jtr_h13_8 jtr_h13_9

theorem jtr_h13_5 : jtrTree 13 49 2 5=false :=
  by decide +kernel

theorem jtr_h13_24576 : jtrTree 13 37 14 24576=false :=
  by decide +kernel

theorem jtr_h13_49154 : jtrTree 13 36 15 49154=false :=
  by decide +kernel

theorem jtr_h13_98310 : jtrTree 13 35 16 98310=false :=
  by decide +kernel

theorem jtr_h13_196622 : jtrTree 13 34 17 196622=false :=
  by decide +kernel

theorem jtr_h13_393246 : jtrTree 13 33 18 393246=false :=
  by decide +kernel

theorem jtr_h13_393247 : jtrTree 13 33 18 393247=false :=
  by decide +kernel

theorem jtr_h13_196623 : jtrTree 13 34 17 196623=false :=
  jtr_split (k:=17) (p:=196623) (s:=33) (by decide) (by decide +kernel) jtr_h13_393246 jtr_h13_393247

theorem jtr_h13_98311 : jtrTree 13 35 16 98311=false :=
  jtr_split (k:=16) (p:=98311) (s:=34) (by decide) (by decide +kernel) jtr_h13_196622 jtr_h13_196623

theorem jtr_h13_49155 : jtrTree 13 36 15 49155=false :=
  jtr_split (k:=15) (p:=49155) (s:=35) (by decide) (by decide +kernel) jtr_h13_98310 jtr_h13_98311

theorem jtr_h13_24577 : jtrTree 13 37 14 24577=false :=
  jtr_split (k:=14) (p:=24577) (s:=36) (by decide) (by decide +kernel) jtr_h13_49154 jtr_h13_49155

theorem jtr_h13_12288 : jtrTree 13 38 13 12288=false :=
  jtr_split (k:=13) (p:=12288) (s:=37) (by decide) (by decide +kernel) jtr_h13_24576 jtr_h13_24577

theorem jtr_h13_12289 : jtrTree 13 38 13 12289=false :=
  by decide +kernel

theorem jtr_h13_6144 : jtrTree 13 39 12 6144=false :=
  jtr_split (k:=12) (p:=6144) (s:=38) (by decide) (by decide +kernel) jtr_h13_12288 jtr_h13_12289

theorem jtr_h13_6145 : jtrTree 13 39 12 6145=false :=
  by decide +kernel

theorem jtr_h13_3072 : jtrTree 13 40 11 3072=false :=
  jtr_split (k:=11) (p:=3072) (s:=39) (by decide) (by decide +kernel) jtr_h13_6144 jtr_h13_6145

theorem jtr_h13_3073 : jtrTree 13 40 11 3073=false :=
  by decide +kernel

theorem jtr_h13_1536 : jtrTree 13 41 10 1536=false :=
  jtr_split (k:=10) (p:=1536) (s:=40) (by decide) (by decide +kernel) jtr_h13_3072 jtr_h13_3073

theorem jtr_h13_1537 : jtrTree 13 41 10 1537=false :=
  by decide +kernel

theorem jtr_h13_768 : jtrTree 13 42 9 768=false :=
  jtr_split (k:=9) (p:=768) (s:=41) (by decide) (by decide +kernel) jtr_h13_1536 jtr_h13_1537

theorem jtr_h13_769 : jtrTree 13 42 9 769=false :=
  by decide +kernel

theorem jtr_h13_384 : jtrTree 13 43 8 384=false :=
  jtr_split (k:=8) (p:=384) (s:=42) (by decide) (by decide +kernel) jtr_h13_768 jtr_h13_769

theorem jtr_h13_385 : jtrTree 13 43 8 385=false :=
  by decide +kernel

theorem jtr_h13_192 : jtrTree 13 44 7 192=false :=
  jtr_split (k:=7) (p:=192) (s:=43) (by decide) (by decide +kernel) jtr_h13_384 jtr_h13_385

theorem jtr_h13_193 : jtrTree 13 44 7 193=false :=
  by decide +kernel

theorem jtr_h13_96 : jtrTree 13 45 6 96=false :=
  jtr_split (k:=6) (p:=96) (s:=44) (by decide) (by decide +kernel) jtr_h13_192 jtr_h13_193

theorem jtr_h13_49664 : jtrTree 13 36 15 49664=false :=
  by decide +kernel

theorem jtr_h13_49665 : jtrTree 13 36 15 49665=false :=
  by decide +kernel

theorem jtr_h13_24832 : jtrTree 13 37 14 24832=false :=
  jtr_split (k:=14) (p:=24832) (s:=36) (by decide) (by decide +kernel) jtr_h13_49664 jtr_h13_49665

theorem jtr_h13_24833 : jtrTree 13 37 14 24833=false :=
  by decide +kernel

theorem jtr_h13_12416 : jtrTree 13 38 13 12416=false :=
  jtr_split (k:=13) (p:=12416) (s:=37) (by decide) (by decide +kernel) jtr_h13_24832 jtr_h13_24833

theorem jtr_h13_12417 : jtrTree 13 38 13 12417=false :=
  by decide +kernel

theorem jtr_h13_6208 : jtrTree 13 39 12 6208=false :=
  jtr_split (k:=12) (p:=6208) (s:=38) (by decide) (by decide +kernel) jtr_h13_12416 jtr_h13_12417

theorem jtr_h13_6209 : jtrTree 13 39 12 6209=false :=
  by decide +kernel

theorem jtr_h13_3104 : jtrTree 13 40 11 3104=false :=
  jtr_split (k:=11) (p:=3104) (s:=39) (by decide) (by decide +kernel) jtr_h13_6208 jtr_h13_6209

theorem jtr_h13_3105 : jtrTree 13 40 11 3105=false :=
  by decide +kernel

theorem jtr_h13_1552 : jtrTree 13 41 10 1552=false :=
  jtr_split (k:=10) (p:=1552) (s:=40) (by decide) (by decide +kernel) jtr_h13_3104 jtr_h13_3105

theorem jtr_h13_1553 : jtrTree 13 41 10 1553=false :=
  by decide +kernel

theorem jtr_h13_776 : jtrTree 13 42 9 776=false :=
  jtr_split (k:=9) (p:=776) (s:=41) (by decide) (by decide +kernel) jtr_h13_1552 jtr_h13_1553

theorem jtr_h13_777 : jtrTree 13 42 9 777=false :=
  by decide +kernel

theorem jtr_h13_388 : jtrTree 13 43 8 388=false :=
  jtr_split (k:=8) (p:=388) (s:=42) (by decide) (by decide +kernel) jtr_h13_776 jtr_h13_777

theorem jtr_h13_389 : jtrTree 13 43 8 389=false :=
  by decide +kernel

theorem jtr_h13_194 : jtrTree 13 44 7 194=false :=
  jtr_split (k:=7) (p:=194) (s:=43) (by decide) (by decide +kernel) jtr_h13_388 jtr_h13_389

theorem jtr_h13_6240 : jtrTree 13 39 12 6240=false :=
  by decide +kernel

theorem jtr_h13_199712 : jtrTree 13 34 17 199712=false :=
  by decide +kernel

theorem jtr_h13_199713 : jtrTree 13 34 17 199713=false :=
  by decide +kernel

theorem jtr_h13_99856 : jtrTree 13 35 16 99856=false :=
  jtr_split (k:=16) (p:=99856) (s:=34) (by decide) (by decide +kernel) jtr_h13_199712 jtr_h13_199713

theorem jtr_h13_99857 : jtrTree 13 35 16 99857=false :=
  by decide +kernel

theorem jtr_h13_49928 : jtrTree 13 36 15 49928=false :=
  jtr_split (k:=15) (p:=49928) (s:=35) (by decide) (by decide +kernel) jtr_h13_99856 jtr_h13_99857

theorem jtr_h13_49929 : jtrTree 13 36 15 49929=false :=
  by decide +kernel

theorem jtr_h13_24964 : jtrTree 13 37 14 24964=false :=
  jtr_split (k:=14) (p:=24964) (s:=36) (by decide) (by decide +kernel) jtr_h13_49928 jtr_h13_49929

theorem jtr_h13_24965 : jtrTree 13 37 14 24965=false :=
  by decide +kernel

theorem jtr_h13_12482 : jtrTree 13 38 13 12482=false :=
  jtr_split (k:=13) (p:=12482) (s:=37) (by decide) (by decide +kernel) jtr_h13_24964 jtr_h13_24965

theorem jtr_h13_12483 : jtrTree 13 38 13 12483=false :=
  by decide +kernel

theorem jtr_h13_6241 : jtrTree 13 39 12 6241=false :=
  jtr_split (k:=12) (p:=6241) (s:=38) (by decide) (by decide +kernel) jtr_h13_12482 jtr_h13_12483

theorem jtr_h13_3120 : jtrTree 13 40 11 3120=false :=
  jtr_split (k:=11) (p:=3120) (s:=39) (by decide) (by decide +kernel) jtr_h13_6240 jtr_h13_6241

theorem jtr_h13_3121 : jtrTree 13 40 11 3121=false :=
  by decide +kernel

theorem jtr_h13_1560 : jtrTree 13 41 10 1560=false :=
  jtr_split (k:=10) (p:=1560) (s:=40) (by decide) (by decide +kernel) jtr_h13_3120 jtr_h13_3121

theorem jtr_h13_1561 : jtrTree 13 41 10 1561=false :=
  by decide +kernel

theorem jtr_h13_780 : jtrTree 13 42 9 780=false :=
  jtr_split (k:=9) (p:=780) (s:=41) (by decide) (by decide +kernel) jtr_h13_1560 jtr_h13_1561

theorem jtr_h13_781 : jtrTree 13 42 9 781=false :=
  by decide +kernel

theorem jtr_h13_390 : jtrTree 13 43 8 390=false :=
  jtr_split (k:=8) (p:=390) (s:=42) (by decide) (by decide +kernel) jtr_h13_780 jtr_h13_781

theorem jtr_h13_200192 : jtrTree 13 34 17 200192=false :=
  by decide +kernel

theorem jtr_h13_400386 : jtrTree 13 33 18 400386=false :=
  by decide +kernel

theorem jtr_h13_800774 : jtrTree 13 32 19 800774=false :=
  by decide +kernel

theorem jtr_h13_1601550 : jtrTree 13 31 20 1601550=false :=
  by decide +kernel

theorem jtr_h13_1601551 : jtrTree 13 31 20 1601551=false :=
  by decide +kernel

theorem jtr_h13_800775 : jtrTree 13 32 19 800775=false :=
  jtr_split (k:=19) (p:=800775) (s:=31) (by decide) (by decide +kernel) jtr_h13_1601550 jtr_h13_1601551

theorem jtr_h13_400387 : jtrTree 13 33 18 400387=false :=
  jtr_split (k:=18) (p:=400387) (s:=32) (by decide) (by decide +kernel) jtr_h13_800774 jtr_h13_800775

theorem jtr_h13_200193 : jtrTree 13 34 17 200193=false :=
  jtr_split (k:=17) (p:=200193) (s:=33) (by decide) (by decide +kernel) jtr_h13_400386 jtr_h13_400387

theorem jtr_h13_100096 : jtrTree 13 35 16 100096=false :=
  jtr_split (k:=16) (p:=100096) (s:=34) (by decide) (by decide +kernel) jtr_h13_200192 jtr_h13_200193

theorem jtr_h13_100097 : jtrTree 13 35 16 100097=false :=
  by decide +kernel

theorem jtr_h13_50048 : jtrTree 13 36 15 50048=false :=
  jtr_split (k:=15) (p:=50048) (s:=35) (by decide) (by decide +kernel) jtr_h13_100096 jtr_h13_100097

theorem jtr_h13_50049 : jtrTree 13 36 15 50049=false :=
  by decide +kernel

theorem jtr_h13_25024 : jtrTree 13 37 14 25024=false :=
  jtr_split (k:=14) (p:=25024) (s:=36) (by decide) (by decide +kernel) jtr_h13_50048 jtr_h13_50049

theorem jtr_h13_25025 : jtrTree 13 37 14 25025=false :=
  by decide +kernel

theorem jtr_h13_12512 : jtrTree 13 38 13 12512=false :=
  jtr_split (k:=13) (p:=12512) (s:=37) (by decide) (by decide +kernel) jtr_h13_25024 jtr_h13_25025

theorem jtr_h13_12513 : jtrTree 13 38 13 12513=false :=
  by decide +kernel

theorem jtr_h13_6256 : jtrTree 13 39 12 6256=false :=
  jtr_split (k:=12) (p:=6256) (s:=38) (by decide) (by decide +kernel) jtr_h13_12512 jtr_h13_12513

theorem jtr_h13_6257 : jtrTree 13 39 12 6257=false :=
  by decide +kernel

theorem jtr_h13_3128 : jtrTree 13 40 11 3128=false :=
  jtr_split (k:=11) (p:=3128) (s:=39) (by decide) (by decide +kernel) jtr_h13_6256 jtr_h13_6257

theorem jtr_h13_3129 : jtrTree 13 40 11 3129=false :=
  by decide +kernel

theorem jtr_h13_1564 : jtrTree 13 41 10 1564=false :=
  jtr_split (k:=10) (p:=1564) (s:=40) (by decide) (by decide +kernel) jtr_h13_3128 jtr_h13_3129

theorem jtr_h13_1565 : jtrTree 13 41 10 1565=false :=
  by decide +kernel

theorem jtr_h13_782 : jtrTree 13 42 9 782=false :=
  jtr_split (k:=9) (p:=782) (s:=41) (by decide) (by decide +kernel) jtr_h13_1564 jtr_h13_1565

theorem jtr_h13_783 : jtrTree 13 42 9 783=false :=
  by decide +kernel

theorem jtr_h13_391 : jtrTree 13 43 8 391=false :=
  jtr_split (k:=8) (p:=391) (s:=42) (by decide) (by decide +kernel) jtr_h13_782 jtr_h13_783

theorem jtr_h13_195 : jtrTree 13 44 7 195=false :=
  jtr_split (k:=7) (p:=195) (s:=43) (by decide) (by decide +kernel) jtr_h13_390 jtr_h13_391

theorem jtr_h13_97 : jtrTree 13 45 6 97=false :=
  jtr_split (k:=6) (p:=97) (s:=44) (by decide) (by decide +kernel) jtr_h13_194 jtr_h13_195

theorem jtr_h13_48 : jtrTree 13 46 5 48=false :=
  jtr_split (k:=5) (p:=48) (s:=45) (by decide) (by decide +kernel) jtr_h13_96 jtr_h13_97

theorem jtr_h13_49 : jtrTree 13 46 5 49=false :=
  by decide +kernel

theorem jtr_h13_24 : jtrTree 13 47 4 24=false :=
  jtr_split (k:=4) (p:=24) (s:=46) (by decide) (by decide +kernel) jtr_h13_48 jtr_h13_49

theorem jtr_h13_25 : jtrTree 13 47 4 25=false :=
  by decide +kernel

theorem jtr_h13_12 : jtrTree 13 48 3 12=false :=
  jtr_split (k:=3) (p:=12) (s:=47) (by decide) (by decide +kernel) jtr_h13_24 jtr_h13_25

theorem jtr_h13_13 : jtrTree 13 48 3 13=false :=
  by decide +kernel

theorem jtr_h13_6 : jtrTree 13 49 2 6=false :=
  jtr_split (k:=2) (p:=6) (s:=48) (by decide) (by decide +kernel) jtr_h13_12 jtr_h13_13

#print axioms jtr_h13_131072
#print axioms jtr_h13_131073
#print axioms jtr_h13_65536
#print axioms jtr_h13_65537
#print axioms jtr_h13_32768
#print axioms jtr_h13_32769
#print axioms jtr_h13_16384
#print axioms jtr_h13_16385
#print axioms jtr_h13_8192
#print axioms jtr_h13_8193
#print axioms jtr_h13_4096
#print axioms jtr_h13_4097
#print axioms jtr_h13_2048
#print axioms jtr_h13_2049
#print axioms jtr_h13_1024
#print axioms jtr_h13_1025
#print axioms jtr_h13_512
#print axioms jtr_h13_513
#print axioms jtr_h13_256
#print axioms jtr_h13_257
#print axioms jtr_h13_128
#print axioms jtr_h13_129
#print axioms jtr_h13_64
#print axioms jtr_h13_65
#print axioms jtr_h13_32
#print axioms jtr_h13_1056
#print axioms jtr_h13_33824
#print axioms jtr_h13_33825
#print axioms jtr_h13_16912
#print axioms jtr_h13_16913
#print axioms jtr_h13_8456
#print axioms jtr_h13_8457
#print axioms jtr_h13_4228
#print axioms jtr_h13_4229
#print axioms jtr_h13_2114
#print axioms jtr_h13_2115
#print axioms jtr_h13_1057
#print axioms jtr_h13_528
#print axioms jtr_h13_529
#print axioms jtr_h13_264
#print axioms jtr_h13_265
#print axioms jtr_h13_132
#print axioms jtr_h13_133
#print axioms jtr_h13_66
#print axioms jtr_h13_34304
#print axioms jtr_h13_34305
#print axioms jtr_h13_17152
#print axioms jtr_h13_17153
#print axioms jtr_h13_8576
#print axioms jtr_h13_8577
#print axioms jtr_h13_4288
#print axioms jtr_h13_4289
#print axioms jtr_h13_2144
#print axioms jtr_h13_68640
#print axioms jtr_h13_68641
#print axioms jtr_h13_34320
#print axioms jtr_h13_34321
#print axioms jtr_h13_17160
#print axioms jtr_h13_17161
#print axioms jtr_h13_8580
#print axioms jtr_h13_8581
#print axioms jtr_h13_4290
#print axioms jtr_h13_4291
#print axioms jtr_h13_2145
#print axioms jtr_h13_1072
#print axioms jtr_h13_1073
#print axioms jtr_h13_536
#print axioms jtr_h13_537
#print axioms jtr_h13_268
#print axioms jtr_h13_269
#print axioms jtr_h13_134
#print axioms jtr_h13_270
#print axioms jtr_h13_271
#print axioms jtr_h13_135
#print axioms jtr_h13_67
#print axioms jtr_h13_33
#print axioms jtr_h13_16
#print axioms jtr_h13_17
#print axioms jtr_h13_8
#print axioms jtr_h13_9
#print axioms jtr_h13_4
#print axioms jtr_h13_5
#print axioms jtr_h13_24576
#print axioms jtr_h13_49154
#print axioms jtr_h13_98310
#print axioms jtr_h13_196622
#print axioms jtr_h13_393246
#print axioms jtr_h13_393247
#print axioms jtr_h13_196623
#print axioms jtr_h13_98311
#print axioms jtr_h13_49155
#print axioms jtr_h13_24577
#print axioms jtr_h13_12288
#print axioms jtr_h13_12289
#print axioms jtr_h13_6144
#print axioms jtr_h13_6145
#print axioms jtr_h13_3072
#print axioms jtr_h13_3073
#print axioms jtr_h13_1536
#print axioms jtr_h13_1537
#print axioms jtr_h13_768
#print axioms jtr_h13_769
#print axioms jtr_h13_384
#print axioms jtr_h13_385
#print axioms jtr_h13_192
#print axioms jtr_h13_193
#print axioms jtr_h13_96
#print axioms jtr_h13_49664
#print axioms jtr_h13_49665
#print axioms jtr_h13_24832
#print axioms jtr_h13_24833
#print axioms jtr_h13_12416
#print axioms jtr_h13_12417
#print axioms jtr_h13_6208
#print axioms jtr_h13_6209
#print axioms jtr_h13_3104
#print axioms jtr_h13_3105
#print axioms jtr_h13_1552
#print axioms jtr_h13_1553
#print axioms jtr_h13_776
#print axioms jtr_h13_777
#print axioms jtr_h13_388
#print axioms jtr_h13_389
#print axioms jtr_h13_194
#print axioms jtr_h13_6240
#print axioms jtr_h13_199712
#print axioms jtr_h13_199713
#print axioms jtr_h13_99856
#print axioms jtr_h13_99857
#print axioms jtr_h13_49928
#print axioms jtr_h13_49929
#print axioms jtr_h13_24964
#print axioms jtr_h13_24965
#print axioms jtr_h13_12482
#print axioms jtr_h13_12483
#print axioms jtr_h13_6241
#print axioms jtr_h13_3120
#print axioms jtr_h13_3121
#print axioms jtr_h13_1560
#print axioms jtr_h13_1561
#print axioms jtr_h13_780
#print axioms jtr_h13_781
#print axioms jtr_h13_390
#print axioms jtr_h13_200192
#print axioms jtr_h13_400386
#print axioms jtr_h13_800774
#print axioms jtr_h13_1601550
#print axioms jtr_h13_1601551
#print axioms jtr_h13_800775
#print axioms jtr_h13_400387
#print axioms jtr_h13_200193
#print axioms jtr_h13_100096
#print axioms jtr_h13_100097
#print axioms jtr_h13_50048
#print axioms jtr_h13_50049
#print axioms jtr_h13_25024
#print axioms jtr_h13_25025
#print axioms jtr_h13_12512
#print axioms jtr_h13_12513
#print axioms jtr_h13_6256
#print axioms jtr_h13_6257
#print axioms jtr_h13_3128
#print axioms jtr_h13_3129
#print axioms jtr_h13_1564
#print axioms jtr_h13_1565
#print axioms jtr_h13_782
#print axioms jtr_h13_783
#print axioms jtr_h13_391
#print axioms jtr_h13_195
#print axioms jtr_h13_97
#print axioms jtr_h13_48
#print axioms jtr_h13_49
#print axioms jtr_h13_24
#print axioms jtr_h13_25
#print axioms jtr_h13_12
#print axioms jtr_h13_13
#print axioms jtr_h13_6

end FiveSeedForest
