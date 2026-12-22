import WintergreenWord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem winter_count (data : Data n S) (free : CamelliaFree n S d)
    (fail : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    let e := padicValNat 2 n
    let N := (forest (ordinary n S) d).card
    let j := bayWidth d
    let h := bayHeight d
    let g := e+4-4*h
    let u := elmDistance e (2*j)
    let r := j-h+2-N
    r%4=1 ∧ 4*e+60≤8*r^2+(u+g+100)*r+43*u+31*g ∧ e<g*r^2 := by
  intro e N j h g u r
  have big : 524599≤e := by
    by_contra! small
    exact (Nat.not_le.mpr fail) (jasmine_pointwise data free small)
  have lg := crocus_log_le big
  obtain ⟨_,_,quad,gap,late,_,edge⟩ := (iris_candidate data free).resolve_left (Nat.not_le.mpr fail)
  have near := late (by change 524288≤e;omega)
  have high := fern_candidate data free
  obtain ⟨q,C,m,side,_,legal,ou,scale,sm⟩ := dill_data data free fail
  obtain ⟨_,_,_,_,_,hj,lo,_⟩ := crocus_side side (by omega)
  have bad : PoppyBad e d := ⟨n,S,data,free,rfl,fail⟩
  obtain ⟨l,q,C,H⟩ := daffodil_base bad
  have hp : 1≤bayHeight d := by
    obtain ⟨_,ph,_⟩ := camellia_leaf data free
    exact (show 1≤2 by decide).trans ph.two_le
  obtain ⟨ok,W,hit⟩ := winter_word H hp hj legal lo
  have mf : 2*(poppyWidth e d/2)=u+g := by
    unfold poppyWidth u g e j h
    omega
  have cost : 6≤poppyWidth e d/2 := by
    suffices lb : 12≤u+g by omega
    have := dill_gap data free fail
    unfold u g j h e elmDistance
    omega
  have raw := winter_raw H ok cost bad hit
  have cr := (daffodil_count data free fail).2
  have res := aralia_odd H.odd
  have := winter_power ok
  rw [cr] at raw res
  have gp : 3≤g := by unfold g e h;omega
  have bound := winter_scale (show u=elmDistance e (2*j) from rfl) hj
    (show g=e+4-4*h from rfl) gp rfl mf raw
  refine ⟨by unfold r j h N;omega,bound,winter_long big near ?_ gp quad ?_ bound⟩
  · unfold g e h
    unfold e at lg
    omega
  · intro last
    unfold g e h at last
    have := (edge (by omega)).2.1
    unfold e
    omega

#print axioms winter_count

end FiveSeedForest
