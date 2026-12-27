import CalatheaLoss
import Mathlib.Data.Nat.Find

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n d t f a b F G k L : ℕ} {S T W V : Finset ℕ}

def cltScore (d : ℕ) (T : Finset ℕ) :=
  Nat.findGreatest (fun i : ℕ => (i:ℚ)≤2*(cltB d:ℚ)*(1-arnRatio T)) (cltB d)

noncomputable def cltCost (d n : ℕ) (S : Finset ℕ) (a : ℕ) :=
  arnCost n S a+d*(cltScore d (arnForest n S a)+min a (cltCut d))

theorem clt_lower (d n : ℕ) (S : Finset ℕ) (a : ℕ) :
    arnCost n S a≤cltCost d n S a :=
  Nat.le_add_right _ _

theorem clt_score_cap (d : ℕ) (T : Finset ℕ) : cltScore d T≤cltB d :=
  Nat.findGreatest_le _

theorem clt_initial (D : Data n S) (d : ℕ) :
    cltCost d n S (padicValNat 2 n)≤oddCost S (sourceForest n S 2)+d*(cltB d+cltCut d) :=
  Nat.add_le_add (arn_initial_bound D)
    (Nat.mul_le_mul_left _ (Nat.add_le_add (clt_score_cap _ _) (min_le_right _ _)))

theorem clt_score_le (d : ℕ) (T : Finset ℕ) :
    (cltScore d T:ℚ)≤2*(cltB d:ℚ)*(1-arnRatio T) := by
  apply Nat.findGreatest_spec
    (P:=fun i : ℕ => (i:ℚ)≤2*(cltB d:ℚ)*(1-arnRatio T)) (Nat.zero_le _)
  rw [Nat.cast_zero]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (arn_upper T))

theorem clt_score_mono (d : ℕ) (inc : W⊆T) : cltScore d W≤cltScore d T := by
  unfold cltScore
  apply Nat.findGreatest_mono_left
  intro i h
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (clt_ratio_le inc) 1)
    (by positivity))

theorem clt_score_step (D : Data n S) (sub : T⊆ordinary n S)
    (inc : W∪V⊆T) (dis : Disjoint W V)
    (gap : (cltB d:ℚ)*arnRatio V+1≤cltB d) : cltScore d W+1≤cltScore d T := by
  have piece : arnRatio T≤arnRatio W*arnRatio V := by
    have h := clt_ratio_le inc
    unfold arnRatio at h ⊢
    rwa [prod_union dis] at h
  have ws : W⊆T := subset_union_left.trans inc
  have first := clt_floor D (ws.trans sub)
  have last := clt_floor D sub
  have scaled := mul_le_mul_of_nonneg_left gap (show 0≤arnRatio W by linarith)
  have bp : 0≤(cltB d:ℚ) := by positivity
  have prod := mul_le_mul_of_nonneg_left piece bp
  have gain : ((cltScore d W+1:ℕ):ℚ)≤2*(cltB d:ℚ)*(1-arnRatio T) := by
    rw [Nat.cast_add,Nat.cast_one]
    nlinarith only [clt_score_le d W,scaled,prod,first]
  have top : ((cltScore d W+1:ℕ):ℚ)≤cltB d := by
    nlinarith only [gain,mul_le_mul_of_nonneg_left last bp]
  exact Nat.le_findGreatest (P:=fun i : ℕ => (i:ℚ)≤2*(cltB d:ℚ)*(1-arnRatio T))
    (by exact_mod_cast top) gain

#print axioms clt_lower
#print axioms clt_score_cap
#print axioms clt_initial
#print axioms clt_score_le
#print axioms clt_score_mono
#print axioms clt_score_step

end FiveSeedForest
