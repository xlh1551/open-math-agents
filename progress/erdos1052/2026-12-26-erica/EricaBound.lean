import EricaReach

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def ercDepth (t e : ℕ) : ℕ :=
  if 68≤t ∧ t%4=0 ∧ e%4=1 then max (t-39) (spnRound (t/2))
  else if 68≤t ∧ t%4=3 ∧ e%4=3 then
    if 132≤t then t-18 else t-14
  else if 124≤t ∧ t%4=3 ∧ e%4=1 then t-26
  else dphDepth t e

theorem erc_gain_zero (tp : 68≤t) (tr : t%4=0) (er : e%4=1) :
    ercDepth t e+(if t=68 then 32 else 36)=dphDepth t e := by
  unfold ercDepth dphDepth
  rw [if_pos ⟨tp,tr,er⟩,if_pos (show 68≤t ∧ (t%4=0 ∧ e%4=1 ∨ t%4=3 ∧ e%4=3) from ⟨tp,Or.inl ⟨tr,er⟩⟩)]
  unfold spnRound
  split <;> omega

theorem erc_gain_three (tp : 68≤t) (tr : t%4=3) (er : e%4=3) :
    ercDepth t e+(if 132≤t then 16 else 12)=dphDepth t e := by
  unfold ercDepth dphDepth
  rw [if_neg (by omega : ¬(68≤t ∧ t%4=0 ∧ e%4=1)),if_pos ⟨tp,tr,er⟩,
    if_pos (show 68≤t ∧ (t%4=0 ∧ e%4=1 ∨ t%4=3 ∧ e%4=3) from ⟨tp,Or.inr ⟨tr,er⟩⟩)]
  unfold spnRound
  split <;> omega

theorem erc_gain_mixed (tp : 124≤t) (tr : t%4=3) (er : e%4=1) :
    ercDepth t e+20=dphDepth t e := by
  unfold ercDepth dphDepth wlwDepth spnDepth spnRound
  norm_num [tr,er,tp]
  omega

theorem erc_cutoff (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t) :
    let k := ercDepth t e
    (2^k+1)*2^(bayWidth d-bayHeight d)≤2^k*(2^bayWidth d-d) := by
  have size := (nym_data bad H).2.1
  have off := H.offset
  have ou := H.ou
  dsimp only [ercDepth]
  split
  next h =>
    have miss := erc_zero bad H h.1 h.2.1 h.2.2
    have eq : spnRound (max (t-36) (t/2))=max (t-39) (spnRound (t/2)) := by
      unfold spnRound
      omega
    rw [←eq]
    exact spn_scale H (by omega) (by omega) miss
  split
  next h =>
    split
    next late =>
      rw [show t-18=spnRound (t-15) by unfold spnRound;omega]
      exact spn_scale H (by omega) (by omega) (erc_later bad H late h.2.1 h.2.2)
    rw [show t-14=spnRound (t-11) by unfold spnRound;omega]
    exact spn_scale H (by omega) (by omega) (erc_three bad H h.1 h.2.1 h.2.2)
  split
  next h =>
    rw [show t-26=spnRound (t-23) by unfold spnRound;omega]
    exact spn_scale H (by omega) (by omega) (erc_mixed bad H h.1 h.2.1 h.2.2)
  exact dph_cutoff bad H tp

open FiveNoFive FiveSuccessorCatalog

theorem erc_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    let δ := 2*padicValNat 2 n-(4*bayHeight d+2*bayWidth d)
    let t := δ/2+3
    let k := ercDepth t (padicValNat 2 n)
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
  exact erc_cutoff fail H (by unfold t at eq;omega)

#print axioms erc_gain_zero
#print axioms erc_gain_three
#print axioms erc_gain_mixed
#print axioms erc_cutoff
#print axioms erc_width

end FiveSeedForest
