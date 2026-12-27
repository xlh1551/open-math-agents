import CallunaLeaf

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n d t f a b r F G k L : ℕ} {S T W V : Finset ℕ}

theorem cln_weight (ro : r∈ordinary n S) (high : 2^b≤r) :
    (2:ℚ)^b*arn_weight r≤1 := by
  obtain ⟨m,r2,_⟩ := mem_filter.mp ro
  have rp := Nat.prime_of_mem_primeFactors m
  have ne : r≠2^b := fun eq => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp
    (rp.dvd_of_dvd_pow (show r∣2^b by rw [eq])))
  have lt : (2:ℚ)^b+1≤r := by exact_mod_cast (show 2^b+1≤r by omega)
  have lo : (2:ℚ)^b≤(r:ℚ)-1 := by linarith
  have pos := lt_of_lt_of_le (show (0:ℚ)<2^b by positivity) lo
  rw [arn_weight,←mul_div_assoc,mul_one,div_le_one pos]
  exact lo

theorem cln_tail (D : Data n S) (no : ¬3∣F)
    (cheap : oddCost S (forest (ordinary n S) F)<d)
    (miss : ∀ r∈forest (ordinary n S) F,r∉clnMarks d S) :
    (2:ℚ)^(cltCut d)*(1-arnRatio (forest (ordinary n S) F))≤2*d := by
  let T := forest (ordinary n S) F
  let L := arn_terminals T
  let P := L.filter fun r => 0<oddCost S {r}
  let b := cltCut d
  have sub : P⊆L := filter_subset _ _
  have leaves : L⊆T := filter_subset _ _
  have vertex : T⊆ordinary n S := filter_subset _ _
  have high : ∀ r∈L,2^b≤r := by
    intro r m
    exact le_of_not_gt (fun h => miss r (leaves m) (cln_small D m cheap h))
  have forms : ∀ r∈L\P,∃ v : ℕ,b<v ∧ Odd v ∧ r+1=2^v := by
    intro r m
    obtain ⟨rm,out⟩ := mem_sdiff.mp m
    have free : oddCost S {r}=0 := Nat.eq_zero_of_not_pos
      (fun h => out (mem_filter.mpr ⟨rm,h⟩))
    exact cln_mersenne D rm no free (high r rm)
  have large : 3≤b := by unfold b cltCut;omega
  have odd : Odd b := Nat.odd_iff.mpr (by unfold b cltCut;omega)
  have series := arn_odd_leaf_series large odd forms
  have count : P.card≤oddCost S T := by
    rw [card_eq_sum_ones,cost_by_vertex]
    apply le_trans _ (sum_le_sum_of_subset (f:=fun r => oddCost S {r}) (sub.trans leaves))
    exact sum_le_sum (fun _ m => (mem_filter.mp m).2)
  have room : (P.card:ℚ)+1≤d := by exact_mod_cast (Nat.succ_le_of_lt (count.trans_lt cheap))
  have paid : (2:ℚ)^b*(∑ r∈P,arn_weight r)≤P.card := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _∈P,(1:ℚ) := sum_le_sum fun r m => cln_weight (vertex (leaves (sub m))) (high r (sub m))
      _ = _ := by simp
  have total := arn_deficit_bound D vertex
  have split : (∑ r∈L\P,arn_weight r)+(∑ r∈P,arn_weight r)=∑ r∈L,arn_weight r := sum_sdiff sub
  change 1-arnRatio T≤2*∑ r∈L,arn_weight r at total
  rw [←split] at total
  change (2:ℚ)^b*(1-arnRatio T)≤2*d
  linarith only [room,series,paid,mul_le_mul_of_nonneg_left total (show (0:ℚ)≤2^b by positivity)]

#print axioms cln_weight
#print axioms cln_tail

end FiveSeedForest
