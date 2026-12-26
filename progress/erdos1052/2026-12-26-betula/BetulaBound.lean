import BetulaCycle

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def btlRare (t e h : ℕ) : Prop :=
  t%1260=1259 ∧ h%1260=1 ∧ (e%60=7 ∨ e%60=31 ∨ e%60=43) ∧ 3790≤Nat.log 2 e

def btlDepth (t e h : ℕ) : ℕ :=
  if 68≤t ∧ (t%4=0 ∧ e%4=1 ∨ t%4=3 ∧ e%4=3) then
    if t%1260=1259 ∧ h%1260=1 ∧ (e%60=7 ∨ e%60=31 ∨ e%60=43) ∧ 3790≤Nat.log 2 e then
      t+2
    else spnRound (t-1)
  else wlwDepth t e

theorem btl_gain (tp : 68≤t) (late : spnLate t e) :
    (btlRare t e h ∧ btlDepth t e h=t+2 ∧ btlDepth t e h+4=wlwDepth t e) ∨
    (¬btlRare t e h ∧ btlDepth t e h+8=wlwDepth t e) := by
  unfold spnLate at late
  unfold btlDepth wlwDepth spnDepth btlRare
  rw [if_pos (And.intro tp late.symm),if_neg (show ¬(t%4=2 ∧ e%4=3) by omega),if_pos late.symm]
  unfold spnRound
  split <;> omega

theorem btl_cutoff (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t) :
    let k := btlDepth t e (bayHeight d)
    (2^k+1)*2^(bayWidth d-bayHeight d)≤2^k*(2^bayWidth d-d) := by
  have ux := H.ux
  have off := H.offset
  have sc := H.scale
  have grade := H.grade
  have sp := H.main.split
  have lt := H.main.lt
  have hp : 5<bayHeight d := by
    have big := (nym_data bad H).1
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h
    omega
  have fit : t+2≤bayWidth d-bayHeight d := by omega
  dsimp only [btlDepth]
  split
  next ok =>
    split
    next rare =>
      apply mlv_scale fit H.band.low
      intro exactTop
      have head := mlv_cut exactTop fit (by omega : t-1≤t+2)
      have out := (btl_exact bad H ok.1 head).2.2.2.2.2
      omega
    next other =>
      apply spn_scale H (by omega) (by omega)
      intro head
      obtain ⟨r,s,v,lim,_⟩ := btl_exact bad H ok.1 head
      exact other ⟨r,s,v,lim⟩
  exact wlw_cut bad H tp

open FiveNoFive FiveSuccessorCatalog

theorem btl_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    let δ := 2*padicValNat 2 n-(4*bayHeight d+2*bayWidth d)
    let t := δ/2+3
    let k := btlDepth t (padicValNat 2 n) (bayHeight d)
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
  exact btl_cutoff fail H (by unfold t at eq;omega)

#print axioms btl_gain
#print axioms btl_cutoff
#print axioms btl_width

end FiveSeedForest
