import UmbellulariaDeeper

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def umbDepth (t e : ℕ) : ℕ :=
  if t%4=2 ∧ e%4=3 then t-9 else spnDepth t e

theorem umb_cut (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t) :
    (2^umbDepth t e+1)*2^(bayWidth d-bayHeight d)≤2^umbDepth t e*(2^bayWidth d-d) := by
  unfold umbDepth
  split
  next pair =>
    have off := H.offset
    have ou := H.ou
    have room := (nym_data bad H).2.1
    have eq : t-9=spnRound (t-6) := by unfold spnRound;omega
    rw [eq]
    exact spn_scale (k:=t-6) H (by omega) (by omega)
      (umb_deeper bad H tp pair.1 pair.2)
  exact spn_cut bad H tp

open FiveNoFive FiveSuccessorCatalog

theorem umb_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    let δ := 2*padicValNat 2 n-(4*bayHeight d+2*bayWidth d)
    let t := δ/2+3
    let k := umbDepth t (padicValNat 2 n)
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
  exact umb_cut fail H (by unfold t at eq;omega)

#print axioms umb_cut
#print axioms umb_width

end FiveSeedForest
