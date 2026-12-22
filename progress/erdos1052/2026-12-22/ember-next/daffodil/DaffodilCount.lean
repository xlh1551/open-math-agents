import DaffodilScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem daffodil_count (data : Data n S) (free : CamelliaFree n S d)
    (fail : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    let N := (forest (ordinary n S) d).card
    let j := bayWidth d
    let h := bayHeight d
    let D := 2^j-d
    xyrisBits D=N ∧ xyrisBits (2^(j-h+1)-D)=j-h+2-N := by
  intro N j h D
  obtain ⟨F,m,nodes,val,_,mm,least,_,width,ht,_⟩ := camellia_decode data free
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by have := data.residue;omega)
  have dvd : F.value∣2^padicValNat 2 n+1 := by rw [val];exact free.2.1
  have large : 361≤padicValNat 2 n := by
    by_contra! lt
    exact (Nat.not_le.mpr fail) (jasmine_pointwise data free (by omega))
  obtain ⟨l,q,C,H⟩ := daffodil_base (show PoppyBad (padicValNat 2 n) d from
    ⟨n,S,data,free,rfl,fail⟩)
  have single := nerine_single F mm least odd dvd large (by rw [←ht];omega)
  have count := aralia_nodes F mm single (by rw [val];exact free.1)
  rw [val,nodes,←width] at count
  change xyrisBits (d-1)+N=j at count
  have hi : d<2^j := Nat.lt_pow_succ_log_self (by decide) _
  have exactN : xyrisBits D=N := by
    have := daffodil_complement (show D+(d-1)+1=2^j by unfold D;have := free.1;omega)
    omega
  refine ⟨exactN,?_⟩
  let R := 2^(j-h+1)-D
  have comp : D+R=2^(j-h+1) := H.comp
  have od : R%2=1 := H.odd
  have := daffodil_complement (show D+(R-1)+1=2^(j-h+1) by omega)
  have := aralia_odd od
  change xyrisBits R=j-h+2-N
  omega

theorem daffodil_card (data : Data n S) (free : CamelliaFree n S d)
    (fail : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    let e := padicValNat 2 n
    let N := (forest (ordinary n S) d).card
    let j := bayWidth d
    let h := bayHeight d
    12*e<25*N^2 ∧ e<12*(e+4-4*h)*(j-h+2-N)^2 := by
  intro e N j h
  have big : 524599≤e := by
    by_contra! small
    exact (Nat.not_le.mpr fail) (jasmine_pointwise data free small)
  have lg := crocus_log_le big
  obtain ⟨_,_,quad,gap,late,_⟩ := (iris_candidate data free).resolve_left (Nat.not_le.mpr fail)
  have near := late (by change 524288≤e;omega)
  have high := fern_candidate data free
  obtain ⟨q,C,m,side,_,_,ou,scale,sm⟩ := dill_data data free fail
  obtain ⟨_,_,_,_,_,hj,_⟩ := crocus_side side (by omega)
  obtain ⟨l,q,C,H⟩ := daffodil_base (show PoppyBad e d from ⟨n,S,data,free,rfl,fail⟩)
  obtain ⟨cn,cr⟩ := daffodil_count data free fail
  have ones := daffodil_ones H
  have zeros := daffodil_raw H
  rw [cn] at ones
  rw [cr] at zeros
  have mf : 2*(poppyWidth e d/2)=poppyWidth e d := by
    unfold poppyWidth e
    omega
  unfold poppyWidth at mf
  exact daffodil_scale big rfl hj rfl near (by unfold e at lg;omega) (by omega)
    quad rfl mf ones zeros

#print axioms daffodil_count
#print axioms daffodil_card

end FiveSeedForest
