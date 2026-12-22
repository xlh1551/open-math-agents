import IndigoPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jasmine_phase (legal : Ivy (d-1)) (dp : 0<d) (sum : d+D=2^j)
    (shape : j=a+h) (oh : h%2=1) (low : 2^a≤D) (high : D<2*2^a) : h%4=1 := by
  rw [shape,add_comm a h,pow_add] at sum
  have base := endive_floor dp sum (by positivity)
  have first : D/2^a=1 := by
    have up := (Nat.div_lt_iff_lt_mul (by positivity : 0<2^a)).mpr high
    have dn := (Nat.le_div_iff_mul_le (by positivity : 0<2^a)).mpr
      (by simpa using low : 1*2^a≤D)
    omega
  rw [first] at base
  have rem := nerine_cycle h
  have digit := nerine_prefix legal a
  have phase : h%4=1 := by
    rcases (show h%4=1 ∨ h%4=3 by omega) with z|z
    · exact z
    rw [z] at rem;omega
  exact phase

open FiveNoFive FiveSuccessorCatalog

theorem jasmine_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    bayHeight d%4=1 := by
  obtain ⟨q,C,m,H,eight,legal,_,_,_⟩ := dill_data D free bad
  have info : 3≤bayHeight d ∧ bayHeight d≤bayWidth d ∧ d<2^bayWidth d ∧
      2^(bayWidth d-bayHeight d)≤2^bayWidth d-d := by
    rcases H with ⟨_,L⟩|⟨_,f,x,_,U⟩
    · exact ⟨L.high,L.ha,L.below,L.low⟩
    exact ⟨U.high,U.hc,U.below,U.low⟩
  obtain ⟨high,hj,below,low⟩ := info
  have up := fern_strict high hj below eight (lantana_near D free bad)
  rw [pow_succ'] at up
  exact jasmine_phase legal (by omega) (Nat.add_sub_of_le below.le)
    (Nat.sub_add_cancel hj).symm (Nat.odd_iff.mp (camellia_leaf D free).2.2) low up

#print axioms jasmine_phase
#print axioms jasmine_height

end FiveSeedForest
