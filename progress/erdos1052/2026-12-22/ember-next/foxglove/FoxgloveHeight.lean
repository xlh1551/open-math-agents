import FoxgloveWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem fox_restrict (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (res : (2:ℤ)^(e/2) ≡ R [ZMOD e])
    (room : 2*bayWidth d-e+16+2*k≤Nat.log 2 e) (sm : |R| < 2^(9+k)) :
    let j := bayWidth d
    let u := 2*j-e
    let g := e+4-4*bayHeight d
    j%2=1 ∧ 3*u+2≤g ∧ u≤17+2*k ∧ g≤59+6*k := by
  intro j u g
  obtain ⟨_,H⟩ := elder_data bad upper
  have ep : 0<e := by have := H.small;omega
  have time := H.time
  have stop := fox_window time ep room sm
  obtain ⟨odd,gap,ub,gb⟩ := (fox_alternative bad upper res).resolve_left stop.not_gt
  refine ⟨odd,gap,fox_caps sm (by omega) ?_ ub gb⟩
  unfold g
  omega

theorem fox_small (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (res : (2:ℤ)^(e/2) ≡ R [ZMOD e]) (sm : |R|≤511) :
    let j := bayWidth d
    let u := 2*j-e
    let g := e+4-4*bayHeight d
    j%2=1 ∧ 3*u+2≤g ∧ u≤17 ∧ g≤59 := by
  obtain ⟨_,H⟩ := elder_data bad upper
  exact fox_restrict bad upper res (k:=0) H.below (by norm_num;omega)

theorem fox_one (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (res : (2:ℤ)^(e/2) ≡ R [ZMOD e]) (one : e%4=1) (sm : |R|≤16383) :
    let j := bayWidth d
    let u := 2*j-e
    let g := e+4-4*bayHeight d
    j%2=1 ∧ 3*u+2≤g ∧ u≤27 ∧ g≤89 := by
  apply fox_restrict bad upper res (k:=5) _ (by norm_num;omega)
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have := (endive_width D free fail upper).2.1 one
  omega

open FiveNoFive FiveSuccessorCatalog

theorem fox_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (upper : padicValNat 2 n<2*bayWidth d)
    (res : (2:ℤ)^(padicValNat 2 n/2) ≡ R [ZMOD padicValNat 2 n])
    (sm : |R|≤511)
    (cut : let e := padicValNat 2 n
           let u := 2*bayWidth d-e
           let g := e+4-4*bayHeight d
           17<u ∨ 59<g ∨ g<3*u+2) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! fail
  have := fox_small ⟨n,S,D,free,rfl,fail⟩ upper res sm
  dsimp only at cut this
  omega

#print axioms fox_restrict
#print axioms fox_small
#print axioms fox_one
#print axioms fox_height

end FiveSeedForest
