import YuccaEndpoint

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem yucca_lower {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    let g := e+4-4*h
    g<u → ∀ w≤u, yuccaCheck u w=true → 2*w<u+g := by
  intro e j h u g gu w wu ok
  by_contra! high
  have no := Nat.not_le.mpr bad
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have ht : 4*h≤e+1 := fern_candidate D free
  have gp : 3≤g := by unfold g;omega
  have split : e=2*j+u := by unfold u at *;omega
  obtain ⟨dp,path,dv⟩ := (camellia_residue D free).resolve_left no
  have eight := (jade_small_mod dv dp.pos).2.2
  have width : 104*elmDistance e (2*j)<e := ((gardenia_data D free).resolve_left no).2.1
  unfold elmDistance at width
  obtain ⟨F,m,_,val,_,mm,least,_,wid,cost,_⟩ := camellia_decode D free
  have dvd : F.value∣2^e+1 := by rw [val];exact free.2.1
  obtain ⟨q,H⟩ := peony_lower F mm least dvd (show e=2*F.width+u by rw [←wid];exact split)
  rw [val,←wid,←cost] at H
  have sharp := fern_strict H.high H.ha H.below eight (lantana_near D free bad)
  have eq : 2*((u+g)/2)=u+g := by unfold g;omega
  have hj : h≤j := H.ha
  have bg : 4*(j-h+1)+u=2*j+g := by unfold g;omega
  have step := gardenia_cap H odd sharp eq bg gu
  have cap := step.trans_le (Nat.pow_le_pow_right (by decide : 0<2)
    (show (u+g)/2≤w by omega))
  exact yucca_sound (yucca_input H odd (wattle_ivy path) eight (by omega) (by omega) wu cap) ok

theorem yucca_gap {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    let g := e+4-4*h
    u≤37 → 4*h+Nat.log 2 e≤e+15 ∨ u<g+16 := by
  intro e j h u g low
  by_cases ok : 4*h+Nat.log 2 e≤e+15
  · exact Or.inl ok
  right
  by_contra! high
  have odd : e%6=1 := D.residue
  have ou : u%2=1 := by unfold u at *;omega
  have hit := yucca_table (by omega : 3≤u) low ou
  have step : 2*yuccaWidth u<u+g := yucca_lower D free (Nat.lt_of_not_ge ok)
    (show g<u by omega) _ (show yuccaWidth u≤u by unfold yuccaWidth;omega) hit
  unfold yuccaWidth at step
  omega

#print axioms yucca_lower
#print axioms yucca_gap

end FiveSeedForest
