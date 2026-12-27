import HalesiaTree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 48000000

theorem hls_h1_4 : hlsTree 1 35 2 4=false :=
  by decide +kernel

theorem hls_h1_5 : hlsTree 1 35 2 5=false :=
  by decide +kernel

theorem hls_h1_6 : hlsTree 1 35 2 6=false :=
  by decide +kernel

theorem hls_h1_14 : hlsTree 1 34 3 14=false :=
  by decide +kernel

theorem hls_h1_30 : hlsTree 1 33 4 30=false :=
  by decide +kernel

theorem hls_h1_62 : hlsTree 1 32 5 62=false :=
  by decide +kernel

theorem hls_h1_126 : hlsTree 1 31 6 126=false :=
  by decide +kernel

theorem hls_h1_254 : hlsTree 1 30 7 254=false :=
  by decide +kernel

theorem hls_h1_510 : hlsTree 1 29 8 510=false :=
  by decide +kernel

theorem hls_h1_1022 : hlsTree 1 28 9 1022=false :=
  by decide +kernel

theorem hls_h1_2046 : hlsTree 1 27 10 2046=false :=
  by decide +kernel

theorem hls_h1_2047 : hlsTree 1 27 10 2047=false :=
  by decide +kernel

theorem hls_h1_1023 : hlsTree 1 28 9 1023=false :=
  hls_split (k:=9) (p:=1023) (s:=27) (by decide) (by decide) hls_h1_2046 hls_h1_2047

theorem hls_h1_511 : hlsTree 1 29 8 511=false :=
  hls_split (k:=8) (p:=511) (s:=28) (by decide) (by decide) hls_h1_1022 hls_h1_1023

theorem hls_h1_255 : hlsTree 1 30 7 255=false :=
  hls_split (k:=7) (p:=255) (s:=29) (by decide) (by decide) hls_h1_510 hls_h1_511

theorem hls_h1_127 : hlsTree 1 31 6 127=false :=
  hls_split (k:=6) (p:=127) (s:=30) (by decide) (by decide) hls_h1_254 hls_h1_255

theorem hls_h1_63 : hlsTree 1 32 5 63=false :=
  hls_split (k:=5) (p:=63) (s:=31) (by decide) (by decide) hls_h1_126 hls_h1_127

theorem hls_h1_31 : hlsTree 1 33 4 31=false :=
  hls_split (k:=4) (p:=31) (s:=32) (by decide) (by decide) hls_h1_62 hls_h1_63

theorem hls_h1_15 : hlsTree 1 34 3 15=false :=
  hls_split (k:=3) (p:=15) (s:=33) (by decide) (by decide) hls_h1_30 hls_h1_31

theorem hls_h1_7 : hlsTree 1 35 2 7=false :=
  hls_split (k:=2) (p:=7) (s:=34) (by decide) (by decide) hls_h1_14 hls_h1_15

theorem hls_search_1 : hlsAll 1=true :=
  hls_all hls_h1_4 hls_h1_5 hls_h1_6 hls_h1_7

theorem hls_h17_4 : hlsTree 17 35 2 4=false :=
  by decide +kernel

theorem hls_h17_5 : hlsTree 17 35 2 5=false :=
  by decide +kernel

theorem hls_h17_6 : hlsTree 17 35 2 6=false :=
  by decide +kernel

theorem hls_h17_14 : hlsTree 17 34 3 14=false :=
  by decide +kernel

theorem hls_h17_15 : hlsTree 17 34 3 15=false :=
  by decide +kernel

theorem hls_h17_7 : hlsTree 17 35 2 7=false :=
  hls_split (k:=2) (p:=7) (s:=34) (by decide) (by decide) hls_h17_14 hls_h17_15

theorem hls_search_17 : hlsAll 17=true :=
  hls_all hls_h17_4 hls_h17_5 hls_h17_6 hls_h17_7

theorem hls_h41_4 : hlsTree 41 35 2 4=false :=
  by decide +kernel

theorem hls_h41_5 : hlsTree 41 35 2 5=false :=
  by decide +kernel

theorem hls_h41_6 : hlsTree 41 35 2 6=false :=
  by decide +kernel

theorem hls_h41_7 : hlsTree 41 35 2 7=false :=
  by decide +kernel

theorem hls_search_41 : hlsAll 41=true :=
  hls_all hls_h41_4 hls_h41_5 hls_h41_6 hls_h41_7

#print axioms hls_h1_4
#print axioms hls_h1_5
#print axioms hls_h1_6
#print axioms hls_h1_14
#print axioms hls_h1_30
#print axioms hls_h1_62
#print axioms hls_h1_126
#print axioms hls_h1_254
#print axioms hls_h1_510
#print axioms hls_h1_1022
#print axioms hls_h1_2046
#print axioms hls_h1_2047
#print axioms hls_h1_1023
#print axioms hls_h1_511
#print axioms hls_h1_255
#print axioms hls_h1_127
#print axioms hls_h1_63
#print axioms hls_h1_31
#print axioms hls_h1_15
#print axioms hls_h1_7
#print axioms hls_search_1
#print axioms hls_h17_4
#print axioms hls_h17_5
#print axioms hls_h17_6
#print axioms hls_h17_14
#print axioms hls_h17_15
#print axioms hls_h17_7
#print axioms hls_search_17
#print axioms hls_h41_4
#print axioms hls_h41_5
#print axioms hls_h41_6
#print axioms hls_h41_7
#print axioms hls_search_41

end FiveSeedForest
