import ThistleWidth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure TulipScale (u g m p n v l a b c r : ℕ) : Prop where
  ps : p=l+a
  ns : n=3*l+b
  ms : m=3*l+c
  vs : v=l+r
  us : u+r=5*l+2*b
  rp : r≤1
  cp : 1≤c
  ap : 4≤a
  lp : 3≤l
  bp : 2*a+c+r≤2*b
  cut : 4*l+1≤u
  deep : 2*p+g≤m

theorem tulip_scale (H : Sweetpea e d j h u g m q)
    (T : Tamarisk d j u q w A n X v L Y)
    (cap : 4*p+g≤u) (lp : 3≤l) (lt : l+4≤p)
    (low : l≤v) (high : v≤l+1) (lim : 3*l<m) :
    ∃ a b c r, TulipScale u g m p n v l a b c r := by
  have t := T.time
  have s := H.scale
  have gap := H.gap
  refine ⟨p-l,n-3*l,m-3*l,v-l,?_⟩
  constructor <;> omega

#print axioms tulip_scale

end FiveSeedForest
