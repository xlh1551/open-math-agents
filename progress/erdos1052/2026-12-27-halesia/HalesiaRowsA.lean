import HalesiaTree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 48000000

theorem hls_h37_8192 : hlsTree 37 24 13 8192=false :=
  by decide +kernel

theorem hls_h37_8193 : hlsTree 37 24 13 8193=false :=
  by decide +kernel

theorem hls_h37_4096 : hlsTree 37 25 12 4096=false :=
  hls_split (k:=12) (p:=4096) (s:=24) (by decide) (by decide) hls_h37_8192 hls_h37_8193

theorem hls_h37_4097 : hlsTree 37 25 12 4097=false :=
  by decide +kernel

theorem hls_h37_2048 : hlsTree 37 26 11 2048=false :=
  hls_split (k:=11) (p:=2048) (s:=25) (by decide) (by decide) hls_h37_4096 hls_h37_4097

theorem hls_h37_2049 : hlsTree 37 26 11 2049=false :=
  by decide +kernel

theorem hls_h37_1024 : hlsTree 37 27 10 1024=false :=
  hls_split (k:=10) (p:=1024) (s:=26) (by decide) (by decide) hls_h37_2048 hls_h37_2049

theorem hls_h37_1025 : hlsTree 37 27 10 1025=false :=
  by decide +kernel

theorem hls_h37_512 : hlsTree 37 28 9 512=false :=
  hls_split (k:=9) (p:=512) (s:=27) (by decide) (by decide) hls_h37_1024 hls_h37_1025

theorem hls_h37_513 : hlsTree 37 28 9 513=false :=
  by decide +kernel

theorem hls_h37_256 : hlsTree 37 29 8 256=false :=
  hls_split (k:=8) (p:=256) (s:=28) (by decide) (by decide) hls_h37_512 hls_h37_513

theorem hls_h37_257 : hlsTree 37 29 8 257=false :=
  by decide +kernel

theorem hls_h37_128 : hlsTree 37 30 7 128=false :=
  hls_split (k:=7) (p:=128) (s:=29) (by decide) (by decide) hls_h37_256 hls_h37_257

theorem hls_h37_129 : hlsTree 37 30 7 129=false :=
  by decide +kernel

theorem hls_h37_64 : hlsTree 37 31 6 64=false :=
  hls_split (k:=6) (p:=64) (s:=30) (by decide) (by decide) hls_h37_128 hls_h37_129

theorem hls_h37_65 : hlsTree 37 31 6 65=false :=
  by decide +kernel

theorem hls_h37_32 : hlsTree 37 32 5 32=false :=
  hls_split (k:=5) (p:=32) (s:=31) (by decide) (by decide) hls_h37_64 hls_h37_65

theorem hls_h37_66 : hlsTree 37 31 6 66=false :=
  by decide +kernel

theorem hls_h37_67 : hlsTree 37 31 6 67=false :=
  by decide +kernel

theorem hls_h37_33 : hlsTree 37 32 5 33=false :=
  hls_split (k:=5) (p:=33) (s:=31) (by decide) (by decide) hls_h37_66 hls_h37_67

theorem hls_h37_16 : hlsTree 37 33 4 16=false :=
  hls_split (k:=4) (p:=16) (s:=32) (by decide) (by decide) hls_h37_32 hls_h37_33

theorem hls_h37_17 : hlsTree 37 33 4 17=false :=
  by decide +kernel

theorem hls_h37_8 : hlsTree 37 34 3 8=false :=
  hls_split (k:=3) (p:=8) (s:=33) (by decide) (by decide) hls_h37_16 hls_h37_17

theorem hls_h37_9 : hlsTree 37 34 3 9=false :=
  by decide +kernel

theorem hls_h37_4 : hlsTree 37 35 2 4=false :=
  hls_split (k:=2) (p:=4) (s:=34) (by decide) (by decide) hls_h37_8 hls_h37_9

theorem hls_h37_5 : hlsTree 37 35 2 5=false :=
  by decide +kernel

theorem hls_h37_6 : hlsTree 37 35 2 6=false :=
  by decide +kernel

theorem hls_h37_14 : hlsTree 37 34 3 14=false :=
  by decide +kernel

theorem hls_h37_30 : hlsTree 37 33 4 30=false :=
  by decide +kernel

theorem hls_h37_62 : hlsTree 37 32 5 62=false :=
  by decide +kernel

theorem hls_h37_126 : hlsTree 37 31 6 126=false :=
  by decide +kernel

theorem hls_h37_254 : hlsTree 37 30 7 254=false :=
  by decide +kernel

theorem hls_h37_510 : hlsTree 37 29 8 510=false :=
  by decide +kernel

theorem hls_h37_1022 : hlsTree 37 28 9 1022=false :=
  by decide +kernel

theorem hls_h37_2046 : hlsTree 37 27 10 2046=false :=
  by decide +kernel

theorem hls_h37_2047 : hlsTree 37 27 10 2047=false :=
  by decide +kernel

theorem hls_h37_1023 : hlsTree 37 28 9 1023=false :=
  hls_split (k:=9) (p:=1023) (s:=27) (by decide) (by decide) hls_h37_2046 hls_h37_2047

theorem hls_h37_511 : hlsTree 37 29 8 511=false :=
  hls_split (k:=8) (p:=511) (s:=28) (by decide) (by decide) hls_h37_1022 hls_h37_1023

theorem hls_h37_255 : hlsTree 37 30 7 255=false :=
  hls_split (k:=7) (p:=255) (s:=29) (by decide) (by decide) hls_h37_510 hls_h37_511

theorem hls_h37_127 : hlsTree 37 31 6 127=false :=
  hls_split (k:=6) (p:=127) (s:=30) (by decide) (by decide) hls_h37_254 hls_h37_255

theorem hls_h37_63 : hlsTree 37 32 5 63=false :=
  hls_split (k:=5) (p:=63) (s:=31) (by decide) (by decide) hls_h37_126 hls_h37_127

theorem hls_h37_31 : hlsTree 37 33 4 31=false :=
  hls_split (k:=4) (p:=31) (s:=32) (by decide) (by decide) hls_h37_62 hls_h37_63

theorem hls_h37_15 : hlsTree 37 34 3 15=false :=
  hls_split (k:=3) (p:=15) (s:=33) (by decide) (by decide) hls_h37_30 hls_h37_31

theorem hls_h37_7 : hlsTree 37 35 2 7=false :=
  hls_split (k:=2) (p:=7) (s:=34) (by decide) (by decide) hls_h37_14 hls_h37_15

theorem hls_search_37 : hlsAll 37=true :=
  hls_all hls_h37_4 hls_h37_5 hls_h37_6 hls_h37_7

#print axioms hls_h37_8192
#print axioms hls_h37_8193
#print axioms hls_h37_4096
#print axioms hls_h37_4097
#print axioms hls_h37_2048
#print axioms hls_h37_2049
#print axioms hls_h37_1024
#print axioms hls_h37_1025
#print axioms hls_h37_512
#print axioms hls_h37_513
#print axioms hls_h37_256
#print axioms hls_h37_257
#print axioms hls_h37_128
#print axioms hls_h37_129
#print axioms hls_h37_64
#print axioms hls_h37_65
#print axioms hls_h37_32
#print axioms hls_h37_66
#print axioms hls_h37_67
#print axioms hls_h37_33
#print axioms hls_h37_16
#print axioms hls_h37_17
#print axioms hls_h37_8
#print axioms hls_h37_9
#print axioms hls_h37_4
#print axioms hls_h37_5
#print axioms hls_h37_6
#print axioms hls_h37_14
#print axioms hls_h37_30
#print axioms hls_h37_62
#print axioms hls_h37_126
#print axioms hls_h37_254
#print axioms hls_h37_510
#print axioms hls_h37_1022
#print axioms hls_h37_2046
#print axioms hls_h37_2047
#print axioms hls_h37_1023
#print axioms hls_h37_511
#print axioms hls_h37_255
#print axioms hls_h37_127
#print axioms hls_h37_63
#print axioms hls_h37_31
#print axioms hls_h37_15
#print axioms hls_h37_7
#print axioms hls_search_37

end FiveSeedForest
