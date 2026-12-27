import CalatheaScore

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n d t f a b F G k L : ℕ} {S T W V : Finset ℕ}

-- A cheap new forest needs one full score unit. For a small index,
-- use the increase of the truncated index instead.
theorem clt_attach (D : Data n S) (d : ℕ) (lt : a<b)
    (pos : 0<G) (clean : ∀ s∈insert 2 S,¬s∣G)
    (cap : (arnU a*G)*shiftProduct (forest (ordinary n S) (arnU a*G))∣2*n)
    (cop : (arnU a).Coprime G)
    (inc : forest (ordinary n S) (arnU a*G)⊆arnForest n S b)
    (factor : L=1 ∨ L=11) (step : (2^a+1)*(L*G)=2^a*2^k+1)
    (paid : 0<oddCost S (forest (ordinary n S) G)) :
    cltCost d n S a+d≤cltCost d n S b := by
  let V := forest (ordinary n S) G
  have old := arn_cost_mono S inc
  rw [arn_sum D cap cop] at old
  change arnCost n S a+oddCost S V≤arnCost n S b at old
  have prime : ∀ p∈ordinary n S,p.Prime :=
    fun _ m => Nat.prime_of_mem_primeFactors (mem_filter.mp m).1
  have split : arnForest n S a∪V⊆arnForest n S b := by
    rw [forest_union prime] at inc
    exact inc
  have mono := clt_score_mono d (show arnForest n S a⊆arnForest n S b from
    subset_union_left.trans split)
  have index : min a (cltCut d)≤min b (cltCut d) := min_le_min lt.le le_rfl
  unfold cltCost
  by_cases large : d≤oddCost S V
  · rw [add_right_comm]
    exact Nat.add_le_add ((Nat.add_le_add_left large _).trans old)
      (Nat.mul_le_mul_left _ (Nat.add_le_add mono index))
  have plus : cltScore d (arnForest n S a)+min a (cltCut d)+1≤
      cltScore d (arnForest n S b)+min b (cltCut d) := by
    by_cases hi : cltCut d≤a
    · have gap := clt_deficit D pos clean (arn_cap cap (dvd_mul_left _ _)) hi factor step
        paid (lt_of_not_ge large)
      have rise := clt_score_step D (show arnForest n S b⊆ordinary n S from filter_subset _ _)
        split (arn_disjoint D cap cop) gap
      omega
    omega
  rw [add_assoc,←Nat.mul_succ]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ plus)

#print axioms clt_attach

end FiveSeedForest
