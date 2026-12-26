import ForsythiaPath

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem frs_outside (tp : 68≤t) (other : ¬(t%4=3 ∧ (e%4=1 ∨ e%4=3))) :
    ercDepth t e≤t-18 := by
  unfold ercDepth dphDepth wlwDepth spnDepth spnRound
  split_ifs <;> omega

theorem frs_weaken (cut : (2^k+1)*D≤2^k*B) (le : k≤l) :
    (2^l+1)*D≤2^l*B := by
  have mult := Nat.mul_le_mul_left (2^(l-k)) cut
  rw [←mul_assoc,←mul_assoc,mul_add,mul_one,←pow_add,Nat.sub_add_cancel le] at mult
  have pos : 1≤2^(l-k) := Nat.one_le_pow _ _ (by decide)
  exact le_trans (Nat.mul_le_mul_right D (Nat.add_le_add_left pos _)) mult

theorem frs_cutoff (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 68≤t) :
    (2^(t-18)+1)*2^(bayWidth d-bayHeight d)≤2^(t-18)*(2^bayWidth d-d) := by
  by_cases late : t%4=3 ∧ (e%4=1 ∨ e%4=3)
  · have size := (nym_data bad H).2.1
    have off := H.offset
    have ou := H.ou
    rw [show t-18=spnRound (t-15) by unfold spnRound;omega]
    exact spn_scale H (by omega) (by omega) (frs_miss bad H tp late.1 late.2)
  exact frs_weaken (erc_cutoff bad H (by omega)) (frs_outside tp late)

open FiveNoFive FiveSuccessorCatalog

theorem frs_uniform {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    let δ := 2*padicValNat 2 n-(4*bayHeight d+2*bayWidth d)
    let t := δ/2+3
    let a := t/2
    68≤t → (2^(t-18)+1)*2^(bayWidth d-bayHeight d)≤2^(t-18)*(2^bayWidth d-d) ∧
    2^a*(2^bayWidth d-d)<(2^(a+1)-1)*2^(bayWidth d-bayHeight d) := by
  intro δ t a tp
  refine ⟨?_,(erc_width D free bad upper).2.2⟩
  obtain ⟨m,T,f,x,q,H⟩ := endive_data D free bad upper
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  unfold elmDistance at sc off
  have gap : 56≤δ := (erc_width D free bad upper).1
  have eq : t=T := by unfold t δ;omega
  rw [eq]
  exact frs_cutoff fail H (by omega)

#print axioms frs_outside
#print axioms frs_weaken
#print axioms frs_cutoff
#print axioms frs_uniform

end FiveSeedForest
