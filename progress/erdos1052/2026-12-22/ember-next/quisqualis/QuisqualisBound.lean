import QuisqualisExclude

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def qisDepth (t : ℕ) : ℕ :=
  min (t-11) (min (max (t-25) ((t+10)/2))
    (min (max (t-48) ((t+16)/2)) (max (t-53) ((t+26)/2))))

theorem qis_bound (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t) :
    2^(qisDepth t)*(2^bayWidth d-d)<
      (2^(qisDepth t+1)-1)*2^(bayWidth d-bayHeight d) := by
  generalize he : qisDepth t=a
  unfold qisDepth at he
  by_cases pa : a=t-11
  · rw [pa]
    exact pav_cut bad H tp
  by_cases first : a=max (t-25) ((t+10)/2)
  · exact qis_cut bad H tp (by omega) (by omega) (by omega)
  by_cases second : a=max (t-48) ((t+16)/2)
  · exact qis_cut19 bad H (by omega) (by omega) (by omega) (by omega)
  exact qis_cut29 bad H (by omega) (by omega) (by omega) (by omega)

open FiveNoFive FiveSuccessorCatalog

theorem qis_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    let δ := 2*padicValNat 2 n-(4*bayHeight d+2*bayWidth d)
    let k := 4*((δ+16)/8)+1
    let a := qisDepth (δ/2+3)
    44≤δ ∧ (2^k+1)*2^(bayWidth d-bayHeight d)≤2^k*(2^bayWidth d-d) ∧
    2^a*(2^bayWidth d-d)<(2^(a+1)-1)*2^(bayWidth d-bayHeight d) := by
  intro δ k a
  have gap := ole_width D free bad upper
  obtain ⟨m,t,f,x,q,H⟩ := endive_data D free bad upper
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  unfold elmDistance at sc off
  refine ⟨by unfold δ; omega,(mlv_width D free bad upper).2,?_⟩
  rw [show a=qisDepth t by unfold a;rw [show δ/2+3=t by unfold δ;omega]]
  exact qis_bound fail H (by omega)

#print axioms qis_bound
#print axioms qis_width

end FiveSeedForest
