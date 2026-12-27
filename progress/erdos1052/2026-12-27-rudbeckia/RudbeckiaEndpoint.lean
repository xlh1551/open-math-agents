import QuesneliaDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M N P R S T U V W X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem rdk_upper_side (H : KalmiaSide e d j h u q C)
    (ou : u%2=1) (high : C=2^u) : e<2*j := by
  rcases H with ⟨cc,_⟩|⟨_,f,x,_,W⟩
  · have : (2:ℕ)≤2^u := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤u by omega)
    omega
  have := W.split
  have := W.lt
  omega

theorem rdk_endpoint {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (fail : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (H : KalmiaSide (padicValNat 2 n) d (bayWidth d) (bayHeight d) u q C)
    (dist : u=elmDistance (padicValNat 2 n) (2*bayWidth d))
    (ou : u%2=1) (big : 65536≤padicValNat 2 n)
    (path : WattlePath d) (eight : d%8=1) (high : C=2^u) : 8*2^u<q := by
  have upper := rdk_upper_side H ou high
  have gap := hls_distance D free fail upper
  let k := (padicValNat 2 n+u)/2-2*bayHeight d
  have width : u+padicValNat 2 n=2*bayWidth d := by unfold elmDistance at dist;omega
  have sc : 2*k+4*bayHeight d=padicValNat 2 n+u := by unfold k;omega
  have strict := (hlsPrior_nerine_scale H (wattle_ivy path) eight
    (lantana_near D free fail) (by omega) (fern_candidate D free)
    (by omega) (by omega) dist sc).2.1
  apply lt_of_le_of_lt _ strict
  rw [show (8:ℕ)=2^3 by decide,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms rdk_upper_side
#print axioms rdk_endpoint

end FiveSeedForest
