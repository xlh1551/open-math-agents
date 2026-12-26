import DaphneShort

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def dphDepth (t e : ℕ) : ℕ :=
  if 68≤t ∧ (t%4=0 ∧ e%4=1 ∨ t%4=3 ∧ e%4=3) then spnRound (t-1)
  else wlwDepth t e

theorem dph_gain (tp : 68≤t) (late : spnLate t e) :
    dphDepth t e+8=wlwDepth t e := by
  unfold spnLate at late
  unfold dphDepth wlwDepth spnDepth
  rw [if_pos (And.intro tp late.symm),if_neg (show ¬(t%4=2 ∧ e%4=3) by omega),if_pos late.symm]
  unfold spnRound
  omega

theorem dph_cutoff (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t) :
    let k := dphDepth t e
    (2^k+1)*2^(bayWidth d-bayHeight d)≤2^k*(2^bayWidth d-d) := by
  dsimp only [dphDepth]
  split
  next ok =>
    have size := (nym_data bad H).2.1
    have off := H.offset
    have ou := H.ou
    exact spn_scale H (by omega) (by omega) (dph_miss bad H ok.1)
  exact wlw_cut bad H tp

open FiveNoFive FiveSuccessorCatalog

theorem dph_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    let δ := 2*padicValNat 2 n-(4*bayHeight d+2*bayWidth d)
    let t := δ/2+3
    let k := dphDepth t (padicValNat 2 n)
    let a := t/2
    56≤δ ∧ (2^k+1)*2^(bayWidth d-bayHeight d)≤2^k*(2^bayWidth d-d) ∧
    2^a*(2^bayWidth d-d)<(2^(a+1)-1)*2^(bayWidth d-bayHeight d) := by
  intro δ t k a
  have old := znb_width D free bad upper
  refine ⟨old.1,?_,old.2.2⟩
  obtain ⟨m,T,f,x,q,H⟩ := endive_data D free bad upper
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  unfold elmDistance at sc off
  have gap : 56≤δ := old.1
  have eq : t=T := by unfold t δ;omega
  unfold k
  rw [eq]
  exact dph_cutoff fail H (by unfold t at eq;omega)

#print axioms dph_gain
#print axioms dph_cutoff
#print axioms dph_width

end FiveSeedForest
