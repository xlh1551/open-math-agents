import YuccaEdgeCase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem yucca_prime_case {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let u := e-2*j
    2*j<e ∧ u%2=1 ∧ ∃ q, YuccaInput u (u-8) d q := by
  intro e j u
  let h := bayHeight d
  let g := e+4-4*h
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have no := Nat.not_le.mpr bad
  obtain ⟨side,q,k,W⟩ := (xenon_witness D free ep).resolve_left no
  have H : PeonyLower e d j h u q := W.lower
  have split := H.split
  have far : 13≤u := W.far
  have bd : 96*e≤17*2^u := ((jade_prime D free ep).resolve_left no).2.1
  have lo := jade_log (u:=u) (k:=2) (show 0<e from ep.pos) (by omega)
  obtain ⟨_,width,_,_,low,cap,_⟩ := (gardenia_data D free).resolve_left no
  have gp : 3≤g := low
  have lim : g≤Nat.log 2 e-12 := cap
  have sharp := fern_strict H.high H.ha H.below
    (jade_small_mod W.dv (by have := H.big;omega)).2.2 (lantana_near D free bad)
  have eq : 2*((u+g)/2)=u+g := by unfold g at *;omega
  have bg : 4*(j-h+1)+u=2*j+g := by have := H.ha;unfold g at *;omega
  have step := gardenia_cap H odd sharp eq bg (by omega)
  have bound := step.trans_le (Nat.pow_le_pow_right (by decide : 0<2)
    (show (u+g)/2≤u-8 by omega))
  change 104*elmDistance e (2*j)<e at width
  unfold elmDistance at width
  exact ⟨side,by omega,q,yucca_input H odd (wattle_ivy W.path)
    (jade_small_mod W.dv (by have := H.big;omega)).2.2 (by omega) (by omega) (by omega) bound⟩

#print axioms yucca_prime_case

end FiveSeedForest
