import DillData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem dill_failure {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    2^39≤padicValNat 2 n ∨ 2*bayWidth d+29≤padicValNat 2 n := by
  rcases dill_gap D free bad with gap|far
  · left
    obtain ⟨large,_,_,_,_,cap,_⟩ :=
      (gardenia_data D free).resolve_left (Nat.not_le.mpr bad)
    by_contra! small
    have log : Nat.log 2 (padicValNat 2 n)<39 :=
      (Nat.log_lt_iff_lt_pow (by decide : 1<2) (by omega : padicValNat 2 n≠0)).mpr small
    omega
  exact Or.inr far

theorem dill_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (small : padicValNat 2 n<2^39) (near : padicValNat 2 n≤2*bayWidth d+28) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  exact ((dill_failure D free bad).resolve_left small.not_ge).not_gt (by omega)

#print axioms dill_failure
#print axioms dill_height

end FiveSeedForest
