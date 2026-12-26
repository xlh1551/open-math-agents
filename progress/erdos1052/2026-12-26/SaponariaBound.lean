import SaponariaEarlier

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def spnRound (i : ℕ) := 4*((i-1)/4)+1

def spnDepth (t e : ℕ) : ℕ :=
  if t%4=0 ∧ e%4=1 ∨ t%4=3 ∧ e%4=3 then 4*((t+5)/4)+1
  else if t%4=2 ∧ e%4=3 then spnRound (t-1)
  else if t%4=3 ∧ e%4=1 then spnRound (t-3)
  else spnRound (t/2)

theorem spn_scale (H : EndiveRecord e d j h u g m t f x q)
    (pos : 1≤k) (fit : k≤j-h) (miss : jsnTop d j h k≠2^k) :
    (2^spnRound k+1)*2^(j-h)≤2^spnRound k*(2^j-d) := by
  unfold spnRound
  apply mlv_scale (k:=4*((k-1)/4)+1) (by omega) H.band.low
  intro head
  exact miss (mlv_extend H head fit (by omega) (by intros;omega))

theorem spn_cut (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t) :
    (2^spnDepth t e+1)*2^(bayWidth d-bayHeight d)≤2^spnDepth t e*(2^bayWidth d-d) := by
  have off := H.offset
  have ou := H.ou
  have room := (nym_data bad H).2.1
  unfold spnDepth
  split
  · exact mlv_upper bad H (by omega) rfl
  next notLate =>
    split
    · apply spn_scale (k:=t-1) H (by omega) (by omega)
      intro head
      have phase := spn_late bad H tp head
      unfold spnLate at phase
      omega
    next rest =>
      split
      next early => exact spn_scale (k:=t-3) H (by omega) (by omega) (spn_earlier bad H tp early.1 early.2)
      next other =>
        apply spn_scale (k:=t/2) H (by omega) (by omega)
        intro head
        have phase := (spn_start bad H head tp le_rfl (by omega)).2
        unfold spnPhase at phase
        omega

open FiveNoFive FiveSuccessorCatalog

theorem spn_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    let δ := 2*padicValNat 2 n-(4*bayHeight d+2*bayWidth d)
    let t := δ/2+3
    let k := spnDepth t (padicValNat 2 n)
    let a := t/2
    44≤δ ∧ (2^k+1)*2^(bayWidth d-bayHeight d)≤2^k*(2^bayWidth d-d) ∧
    2^a*(2^bayWidth d-d)<(2^(a+1)-1)*2^(bayWidth d-bayHeight d) := by
  intro δ t k a
  have old := rll_uniform D free bad upper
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
  exact spn_cut fail H (by unfold t at eq;omega)

theorem spn_gap44 {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d)
    (gap : 2*padicValNat 2 n-(4*bayHeight d+2*bayWidth d)=44) :
    513*2^(bayWidth d-bayHeight d)≤512*(2^bayWidth d-d) ∧
    4096*(2^bayWidth d-d)<8191*2^(bayWidth d-bayHeight d) := by
  have hit := (spn_width D free bad upper).2
  have depth : spnDepth (44/2+3) (padicValNat 2 n)=9 := by
    unfold spnDepth
    split
    · omega
    split
    · omega
    split
    · omega
    · decide
  rw [gap,depth] at hit
  exact hit

#print axioms spn_scale
#print axioms spn_cut
#print axioms spn_width
#print axioms spn_gap44

end FiveSeedForest
