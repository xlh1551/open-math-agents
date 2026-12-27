import GleditsiaFirst

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 48000000

theorem glt_h13_4 : gltTree 13 30 2 4=false :=
  by decide +kernel

theorem glt_h13_5 : gltTree 13 30 2 5=false :=
  by decide +kernel

theorem glt_h13_6 : gltTree 13 30 2 6=false :=
  by decide +kernel

theorem glt_h13_14 : gltTree 13 29 3 14=false :=
  by decide +kernel

theorem glt_h13_30 : gltTree 13 28 4 30=false :=
  by decide +kernel

theorem glt_h13_31 : gltTree 13 28 4 31=false :=
  by decide +kernel

theorem glt_h13_15 : gltTree 13 29 3 15=false :=
  glt_split (k:=3) (p:=15) (s:=28) (by decide) glt_h13_30 glt_h13_31

theorem glt_h13_7 : gltTree 13 30 2 7=false :=
  glt_split (k:=2) (p:=7) (s:=29) (by decide) glt_h13_14 glt_h13_15

theorem glt_search_13 : gltAll 13=true :=
  glt_all glt_h13_4 glt_h13_5 glt_h13_6 glt_h13_7

theorem glt_h1_4 : gltTree 1 30 2 4=false :=
  by decide +kernel

theorem glt_h1_5 : gltTree 1 30 2 5=false :=
  by decide +kernel

theorem glt_h1_6 : gltTree 1 30 2 6=false :=
  by decide +kernel

theorem glt_h1_14 : gltTree 1 29 3 14=false :=
  by decide +kernel

theorem glt_h1_30 : gltTree 1 28 4 30=false :=
  by decide +kernel

theorem glt_h1_31 : gltTree 1 28 4 31=false :=
  by decide +kernel

theorem glt_h1_15 : gltTree 1 29 3 15=false :=
  glt_split (k:=3) (p:=15) (s:=28) (by decide) glt_h1_30 glt_h1_31

theorem glt_h1_7 : gltTree 1 30 2 7=false :=
  glt_split (k:=2) (p:=7) (s:=29) (by decide) glt_h1_14 glt_h1_15

theorem glt_search_1 : gltAll 1=true :=
  glt_all glt_h1_4 glt_h1_5 glt_h1_6 glt_h1_7

theorem glt_h17_4 : gltTree 17 30 2 4=false :=
  by decide +kernel

theorem glt_h17_5 : gltTree 17 30 2 5=false :=
  by decide +kernel

theorem glt_h17_6 : gltTree 17 30 2 6=false :=
  by decide +kernel

theorem glt_h17_7 : gltTree 17 30 2 7=false :=
  by decide +kernel

theorem glt_search_17 : gltAll 17=true :=
  glt_all glt_h17_4 glt_h17_5 glt_h17_6 glt_h17_7

#print axioms glt_h13_4
#print axioms glt_h13_5
#print axioms glt_h13_6
#print axioms glt_h13_14
#print axioms glt_h13_30
#print axioms glt_h13_31
#print axioms glt_h13_15
#print axioms glt_h13_7
#print axioms glt_search_13
#print axioms glt_h1_4
#print axioms glt_h1_5
#print axioms glt_h1_6
#print axioms glt_h1_14
#print axioms glt_h1_30
#print axioms glt_h1_31
#print axioms glt_h1_15
#print axioms glt_h1_7
#print axioms glt_search_1
#print axioms glt_h17_4
#print axioms glt_h17_5
#print axioms glt_h17_6
#print axioms glt_h17_7
#print axioms glt_search_17

end FiveSeedForest
