import ViscariaExtension

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem vsc_limit (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (tr : t%4=2) (er : e%4=3) :
    ∃ a, a≤m ∧ spnRound a=max (t-29) (spnRound (t/2)) ∧
      jsnTop d (bayWidth d) (bayHeight d) a≠2^a ∧ 1≤a := by
  have mt : t≤m := by have := H.offset;have := H.ou;omega
  by_cases small : t<30
  · exact ⟨max (t-18) (t/2),by omega,by unfold spnRound;omega,
      vsc_exclude bad H tp tr er,by omega⟩
  by_cases mid : t<52
  · refine ⟨max (t-22) (t/2),by omega,by unfold spnRound;omega,?_,by omega⟩
    intro head
    have path := vsc_start (k:=t-22) (s:=28) (w:=21) bad H tp tr er head
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact Bool.noConfusion (path.symm.trans vsc_middle)
  refine ⟨max (t-26) (t/2),by omega,by unfold spnRound;omega,?_,by omega⟩
  intro head
  have path := vsc_start (k:=t-26) (s:=50) (w:=25) bad H tp tr er head
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact Bool.noConfusion (path.symm.trans vsc_further)

def vscDepth (t e : ℕ) : ℕ :=
  if t%4=2 ∧ e%4=3 then max (t-29) (spnRound (t/2)) else spnDepth t e

theorem vsc_cut (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t) :
    (2^vscDepth t e+1)*2^(bayWidth d-bayHeight d)≤2^vscDepth t e*(2^bayWidth d-d) := by
  unfold vscDepth
  split
  next pair =>
    obtain ⟨a,dep,eq,miss,pos⟩ := vsc_limit bad H tp pair.1 pair.2
    rw [←eq]
    exact spn_scale H pos (dep.trans (nym_data bad H).2.1) miss
  exact spn_cut bad H tp

open FiveNoFive FiveSuccessorCatalog

theorem vsc_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    let δ := 2*padicValNat 2 n-(4*bayHeight d+2*bayWidth d)
    let t := δ/2+3
    let k := vscDepth t (padicValNat 2 n)
    let a := t/2
    44≤δ ∧ (2^k+1)*2^(bayWidth d-bayHeight d)≤2^k*(2^bayWidth d-d) ∧
    2^a*(2^bayWidth d-d)<(2^(a+1)-1)*2^(bayWidth d-bayHeight d) := by
  intro δ t k a
  have old := spn_width D free bad upper
  refine ⟨old.1,?_,old.2.2⟩
  obtain ⟨m,T,f,x,q,H⟩ := endive_data D free bad upper
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  unfold elmDistance at sc off
  have gap : 44≤δ := old.1
  have eq : t=T := by unfold t δ;omega
  unfold k
  rw [eq]
  exact vsc_cut fail H (by unfold t at eq;omega)

#print axioms vsc_limit
#print axioms vsc_cut
#print axioms vsc_width

end FiveSeedForest
