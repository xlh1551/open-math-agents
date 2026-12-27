import CallunaTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n d t f a b r F G k L : ℕ} {S T W V : Finset ℕ}

noncomputable def clnScore (d : ℕ) (S T : Finset ℕ) := (T∩clnMarks d S).card

noncomputable def clnCost (d n : ℕ) (S : Finset ℕ) (a : ℕ) :=
  arnCost n S a+d*(clnScore d S (arnForest n S a)+min a (cltCut d))

theorem cln_lower (d n : ℕ) (S : Finset ℕ) (a : ℕ) :
    arnCost n S a≤clnCost d n S a :=
  Nat.le_add_right _ _

theorem cln_initial (D : Data n S) (d : ℕ) :
    clnCost d n S (padicValNat 2 n)≤
      oddCost S (sourceForest n S 2)+d*((cltCut d+1)*d^5+cltCut d) := by
  have cap : clnScore d S (arnForest n S (padicValNat 2 n))≤(cltCut d+1)*d^5 :=
    (card_le_card inter_subset_right).trans (cln_card D.shape)
  exact Nat.add_le_add (arn_initial_bound D)
    (Nat.mul_le_mul_left _ (Nat.add_le_add cap (min_le_right _ _)))

theorem cln_mono (d : ℕ) (S : Finset ℕ) (inc : W⊆T) : clnScore d S W≤clnScore d S T :=
  card_le_card (inter_subset_inter inc Subset.rfl)

theorem cln_rise (D : Data n S) (no : ¬3∣F)
    (inc : W∪forest (ordinary n S) F⊆T)
    (dis : Disjoint W (forest (ordinary n S) F))
    (cheap : oddCost S (forest (ordinary n S) F)<d)
    (gap : (cltB d:ℚ)*arnRatio (forest (ordinary n S) F)+1≤cltB d) :
    clnScore d S W+1≤clnScore d S T := by
  have hit : ∃ r∈forest (ordinary n S) F,r∈clnMarks d S := by
    by_contra! miss
    have tail := cln_tail D no cheap miss
    have lo := mul_le_mul_of_nonneg_left gap (show (0:ℚ)≤2^(cltCut d) by positivity)
    have hi := mul_le_mul_of_nonneg_left tail (show (0:ℚ)≤cltB d by positivity)
    have top : 2*(d:ℚ)*cltB d<2^(cltCut d) := by exact_mod_cast cln_height d
    linarith only [lo,hi,top]
  obtain ⟨r,rm,marked⟩ := hit
  have out : r∉W∩clnMarks d S :=
    fun h => disjoint_left.mp dis (mem_inter.mp h).1 rm
  have sub : insert r (W∩clnMarks d S)⊆T∩clnMarks d S :=
    insert_subset (mem_inter.mpr ⟨inc (mem_union_right _ rm),marked⟩)
      (inter_subset_inter (subset_union_left.trans inc) Subset.rfl)
  have le := card_le_card sub
  rw [card_insert_of_notMem out] at le
  exact le

#print axioms cln_lower
#print axioms cln_initial
#print axioms cln_mono
#print axioms cln_rise

end FiveSeedForest
