import GleditsiaPath

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 48000000

theorem glt_h37_4 : gltTree 37 30 2 4=false :=
  by decide +kernel

theorem glt_h37_5 : gltTree 37 30 2 5=false :=
  by decide +kernel

theorem glt_h37_6 : gltTree 37 30 2 6=false :=
  by decide +kernel

theorem glt_h37_14 : gltTree 37 29 3 14=false :=
  by decide +kernel

theorem glt_h37_30 : gltTree 37 28 4 30=false :=
  by decide +kernel

theorem glt_h37_62 : gltTree 37 27 5 62=false :=
  by decide +kernel

theorem glt_h37_126 : gltTree 37 26 6 126=false :=
  by decide +kernel

theorem glt_h37_254 : gltTree 37 25 7 254=false :=
  by decide +kernel

theorem glt_h37_255 : gltTree 37 25 7 255=false :=
  by decide +kernel

theorem glt_h37_127 : gltTree 37 26 6 127=false :=
  glt_split (k:=6) (p:=127) (s:=25) (by decide) glt_h37_254 glt_h37_255

theorem glt_h37_63 : gltTree 37 27 5 63=false :=
  glt_split (k:=5) (p:=63) (s:=26) (by decide) glt_h37_126 glt_h37_127

theorem glt_h37_31 : gltTree 37 28 4 31=false :=
  glt_split (k:=4) (p:=31) (s:=27) (by decide) glt_h37_62 glt_h37_63

theorem glt_h37_15 : gltTree 37 29 3 15=false :=
  glt_split (k:=3) (p:=15) (s:=28) (by decide) glt_h37_30 glt_h37_31

theorem glt_h37_7 : gltTree 37 30 2 7=false :=
  glt_split (k:=2) (p:=7) (s:=29) (by decide) glt_h37_14 glt_h37_15

theorem glt_search_37 : gltAll 37=true :=
  glt_all glt_h37_4 glt_h37_5 glt_h37_6 glt_h37_7

#print axioms glt_h37_4
#print axioms glt_h37_5
#print axioms glt_h37_6
#print axioms glt_h37_14
#print axioms glt_h37_30
#print axioms glt_h37_62
#print axioms glt_h37_126
#print axioms glt_h37_254
#print axioms glt_h37_255
#print axioms glt_h37_127
#print axioms glt_h37_63
#print axioms glt_h37_31
#print axioms glt_h37_15
#print axioms glt_h37_7
#print axioms glt_search_37

end FiveSeedForest
