import NerineExtra

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nerine_forest (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (prime : ∀p∈F.nodes,Nat.Prime p) (odd : Odd e) (res : e%6=1) (five : ¬5∣e)
    (dvd : F.value∣2^e+1) (large : 361≤e) (pp : p.Prime) (fac : e=p^2)
    (oh : F.cost m%2=1) (height : 4*F.cost m≤e+1)
    (gap : e+4-4*F.cost m≤Nat.log 2 e+10)
    (width : elmDistance e (2*F.width)≤Nat.log 2 e+3) :
    let u := elmDistance e (2*F.width)
    let g := e+4-4*F.cost m
    Nat.log 2 e+10≤max (2*u) (u+g) ∧
    (e<2*F.width → Nat.log 2 e+11≤max (2*u) (u+g) ∧ 8*F.cost m+Nat.log 2 e+14≤2*e ∧
      u+8≤g ∧ Nat.log 2 e+14≤u+g) := by
  intro u g
  have op : Odd p := pp.odd_of_ne_two (by intro eq;rw [eq] at fac;omega)
  have ou : u%2=1 := by unfold u elmDistance;omega
  let k := (e+u)/2-2*F.cost m
  have sc : 2*k+4*F.cost m=e+u := by unfold k;omega
  have single := nerine_single F mm least odd dvd large gap
  obtain ⟨legal,dv⟩ := nerine_residue F mm least prime single odd res five dvd large width
  have eight := (jade_small_mod dv (show 0<F.value by have := nettle_value_large F mm least;omega)).2.2
  obtain ⟨q,C,H⟩ := kalmia_index F mm least odd dvd
  obtain ⟨room,lo,hi⟩ := nerine_scale H legal eight (sage_single F mm least single)
    large height gap width rfl sc
  obtain ⟨a,b⟩ := nerine_distance H pp op fac large dv legal oh ou room sc lo hi
  refine ⟨nerine_max (b:=9) fac (by omega) height sc hi a (by decide),?_⟩
  intro side
  refine ⟨nerine_max (b:=10) fac (by omega) height sc hi (b side) (by decide),?_⟩
  have ee : e%8=1 := by rw [fac];exact nerine_eight op
  have up : u≤g+2 := (gardenia_wide F mm least odd dvd single side).1
  have gr := (nerine_growth large).2
  have wu : u≤Nat.log 2 e+3 := width
  have ku : k≤Nat.log 2 e+4 := by omega
  have lim := nerine_limit H sc ku
  have dist : u=elmDistance e (2*F.width) := rfl
  unfold elmDistance at dist
  have band := (lantana_frame (r:=7) (s:=Nat.log 2 e+11) H sc legal eight
    (sage_single F mm least single) (by omega) (by omega) (by omega) lim le_rfl).1
  change KalmiaSide e F.value F.width (F.cost m) u q C at H
  rcases H with ⟨_,L⟩|⟨_,f,x,ux,W⟩
  · have := L.split;omega
  have wide : u+8≤g := by
    rw [ux] at sc up ⊢
    exact nerine_better W band eight ee oh sc height up
  rcases nerine_gain W pp op fac large dv legal oh ou ux room sc lo hi with qbig|bbig
  · have := nerine_power (b:=13) fac (by omega) (qbig.trans hi) (by decide)
    unfold g at wide ⊢;omega
  have := nerine_power (b:=10) fac (by omega) bbig (by decide)
  unfold g at wide ⊢;omega

#print axioms nerine_forest

end FiveSeedForest
