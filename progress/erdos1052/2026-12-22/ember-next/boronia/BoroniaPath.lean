import AlliumStep

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem bor_path (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (cases : t=12 ∧ e%4=3 ∨ t=13 ∧ e%4=1) (at18 : zabCenter 18
      (jsnTop d (bayWidth d) (bayHeight d) 18) (jsnBottom q m 18))
    (start : 18≤k) (deep : k≤m) :
    zabCenter k (jsnTop d (bayWidth d) (bayHeight d) k) (jsnBottom q m k) := by
  induction k, start using Nat.le_induction with
  | base => exact at18
  | succ k start ih =>
    have size := (nym_data bad H).2.1
    obtain ⟨i,ii,pi⟩ := jsn_child (y:=2^bayWidth d-d)
      (show k+1≤bayWidth d-bayHeight d by omega)
    obtain ⟨b,bb,nb⟩ := jsn_child (y:=q-1) deep
    have ok := yus_node bad H rfl (rfl : e%4=e%4) (by omega : 2≤k+1) deep
    unfold jsnTop jsnBottom at ok ⊢
    rw [pi,nb] at ok ⊢
    exact allm_step cases start (ih (by omega)) ii bb ok

theorem bor_no (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (cases : t=12 ∧ e%4=3 ∨ t=13 ∧ e%4=1) : False := by
  have check : zabAll (e%4) t=true := by
    rcases cases with ⟨ht,hw⟩|⟨ht,hw⟩
    · rw [ht,hw];exact zab_twelve
    rw [ht,hw];exact zab_thirteen
  obtain ⟨start,at18⟩ := zab_start bad H (by omega) check
  obtain ⟨X,Y,_,bot,z⟩ := bor_path bad H cases at18 start le_rfl
  simp only [jsnBottom,Nat.sub_self,pow_zero,Nat.div_one] at bot
  exact zab_far bad H (by omega) Y (by unfold zabPair at z;omega) bot

open FiveNoFive FiveSuccessorCatalog

theorem bor_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let r := 4*h+2*j
    (e%4=1 → r+10=2*e ∨ r+18=2*e ∨ r+24≤2*e) ∧
    (e%4=3 → r=2*e ∨ r+8=2*e ∨ r+16=2*e ∨ r+24≤2*e) ∧
    (2*e<r+16 → h%1260=1 ∧ 2^2534≤e) := by
  intro e j h r
  obtain ⟨m,t,f,x,q,H⟩ := endive_data D free bad upper
  have fail : PoppyBad e d := ⟨n,S,D,free,rfl,bad⟩
  have cases := yus_cases fail H
  have no : ¬(t=12 ∧ e%4=3 ∨ t=13 ∧ e%4=1) := fun c => bor_no fail H c
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  have phase := H.main.split
  have ou := H.ou
  unfold elmDistance at sc off ou
  refine ⟨by omega,by omega,?_⟩
  intro sm
  exact wei_limit D free bad upper (by omega)

#print axioms bor_path
#print axioms bor_no
#print axioms bor_width

end FiveSeedForest
