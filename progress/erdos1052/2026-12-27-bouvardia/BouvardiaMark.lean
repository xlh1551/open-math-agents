import BouvardiaLeaves

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n t f a b F q r z : ℕ} {S T : Finset ℕ}

def bovMark (T : Finset ℕ) := (T∩{7,31}).card

noncomputable def bovU (n : ℕ) (S : Finset ℕ) (a : ℕ) :=
  arnCost n S a+bovMark (arnForest n S a)

noncomputable def bovH (n : ℕ) (S : Finset ℕ) (a : ℕ) :=
  btoCost n S a+bovMark (forest (ordinary n S) (btoH a))

theorem bov_lower (n : ℕ) (S : Finset ℕ) (a : ℕ) : arnCost n S a≤bovU n S a :=
  Nat.le_add_right _ _

theorem bov_initial (D : Data n S) :
    bovU n S (padicValNat 2 n)≤oddCost S (sourceForest n S 2)+2 := by
  apply Nat.add_le_add (arn_initial_bound D)
  exact (card_le_card inter_subset_right).trans (by decide : ({7,31} : Finset ℕ).card≤2)

theorem bov_mono {V : Finset ℕ} (sub : T⊆V) : bovMark T≤bovMark V :=
  card_le_card (inter_subset_inter sub Subset.rfl)

theorem bov_add {G : ℕ} (D : Data n S)
    (cap : (F*G)*shiftProduct (forest (ordinary n S) (F*G))∣2*n) (cop : F.Coprime G) :
    bovMark (forest (ordinary n S) (F*G))=
      bovMark (forest (ordinary n S) F)+bovMark (forest (ordinary n S) G) := by
  have prime : ∀ p∈ordinary n S,p.Prime :=
    fun _ m => Nat.prime_of_mem_primeFactors (mem_filter.mp m).1
  unfold bovMark
  rw [forest_union prime,union_inter_distrib_right,card_union_of_disjoint]
  exact (arn_disjoint D cap cop).mono inter_subset_left inter_subset_left

theorem bov_floor (D : Data n S) (sub : T⊆ordinary n S) (no3 : 3∉T)
    (no7 : 7∉T) (no31 : 31∉T)
    (balance : F*shiftProduct T=2^(charge T 2)*z*(∏ q∈T,q))
    (cheap : oddCost S T=1) (zm : z∈S) (rm : r∈T) (dv : z∣r+1) :
    7/8≤arnRatio T ∧ (z=17 → 189/200≤arnRatio T) := by
  let L := arn_terminals T
  have forms : ∀ q∈L.erase r,∃ v : ℕ,5<v ∧ Odd v ∧ q+1=2^v := by
    intro q m
    obtain ⟨ne,qm⟩ := mem_erase.mp m
    exact bov_leaf D sub no3 no7 no31 balance ((D.repeated z).mp zm).1 qm
      (bov_other D cheap rm zm dv (mem_filter.mp qm).1 ne)
  have series := arn_odd_leaf_series (by decide : 3≤(5:ℕ)) ⟨2,rfl⟩ forms
  norm_num1 at series
  have loss : (∑ q∈L,arn_weight q)≤(∑ q∈L.erase r,arn_weight q)+arn_weight r := by
    by_cases m : r∈L
    · exact (sum_erase_add _ arn_weight m).ge
    rw [erase_eq_of_notMem m]
    have rp := Nat.prime_of_mem_primeFactors (mem_filter.mp (sub rm)).1
    have le : (1:ℚ)<r := by exact_mod_cast rp.one_lt
    exact le_add_of_nonneg_right (by unfold arn_weight;positivity)
  have deficit : 1-arnRatio T≤2*∑ q∈L,arn_weight q := arn_deficit_bound D sub
  obtain ⟨first,second⟩ := bov_weight D (sub rm) (fun e => no3 (e ▸ rm)) zm dv
  exact ⟨by linarith only [series,loss,deficit,first],
    fun h => by linarith only [series,loss,deficit,second h]⟩

#print axioms bov_lower
#print axioms bov_initial
#print axioms bov_mono
#print axioms bov_add
#print axioms bov_floor

end FiveSeedForest
