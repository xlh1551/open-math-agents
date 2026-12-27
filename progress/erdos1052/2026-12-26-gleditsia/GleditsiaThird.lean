import GleditsiaSecond

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 48000000

theorem glt_h29_4 : gltTree 29 30 2 4=false :=
  by decide +kernel

theorem glt_h29_5 : gltTree 29 30 2 5=false :=
  by decide +kernel

theorem glt_h29_6 : gltTree 29 30 2 6=false :=
  by decide +kernel

theorem glt_h29_7 : gltTree 29 30 2 7=false :=
  by decide +kernel

theorem glt_search_29 : gltAll 29=true :=
  glt_all glt_h29_4 glt_h29_5 glt_h29_6 glt_h29_7

theorem glt_h41_4 : gltTree 41 30 2 4=false :=
  by decide +kernel

theorem glt_h41_5 : gltTree 41 30 2 5=false :=
  by decide +kernel

theorem glt_h41_6 : gltTree 41 30 2 6=false :=
  by decide +kernel

theorem glt_h41_7 : gltTree 41 30 2 7=false :=
  by decide +kernel

theorem glt_search_41 : gltAll 41=true :=
  glt_all glt_h41_4 glt_h41_5 glt_h41_6 glt_h41_7

theorem glt_h49_4 : gltTree 49 30 2 4=false :=
  by decide +kernel

theorem glt_h49_5 : gltTree 49 30 2 5=false :=
  by decide +kernel

theorem glt_h49_6 : gltTree 49 30 2 6=false :=
  by decide +kernel

theorem glt_h49_7 : gltTree 49 30 2 7=false :=
  by decide +kernel

theorem glt_search_49 : gltAll 49=true :=
  glt_all glt_h49_4 glt_h49_5 glt_h49_6 glt_h49_7

theorem glt_h53_4 : gltTree 53 30 2 4=false :=
  by decide +kernel

theorem glt_h53_5 : gltTree 53 30 2 5=false :=
  by decide +kernel

theorem glt_h53_6 : gltTree 53 30 2 6=false :=
  by decide +kernel

theorem glt_h53_14 : gltTree 53 29 3 14=false :=
  by decide +kernel

theorem glt_h53_15 : gltTree 53 29 3 15=false :=
  by decide +kernel

theorem glt_h53_7 : gltTree 53 30 2 7=false :=
  glt_split (k:=2) (p:=7) (s:=29) (by decide) glt_h53_14 glt_h53_15

theorem glt_search_53 : gltAll 53=true :=
  glt_all glt_h53_4 glt_h53_5 glt_h53_6 glt_h53_7

#print axioms glt_h29_4
#print axioms glt_h29_5
#print axioms glt_h29_6
#print axioms glt_h29_7
#print axioms glt_search_29
#print axioms glt_h41_4
#print axioms glt_h41_5
#print axioms glt_h41_6
#print axioms glt_h41_7
#print axioms glt_search_41
#print axioms glt_h49_4
#print axioms glt_h49_5
#print axioms glt_h49_6
#print axioms glt_h49_7
#print axioms glt_search_49
#print axioms glt_h53_4
#print axioms glt_h53_5
#print axioms glt_h53_6
#print axioms glt_h53_14
#print axioms glt_h53_15
#print axioms glt_h53_7
#print axioms glt_search_53

end FiveSeedForest
