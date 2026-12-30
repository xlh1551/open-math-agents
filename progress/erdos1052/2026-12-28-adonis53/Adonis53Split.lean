import Adonis53Test
import Adonis53Tail
import Adonis53Residue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n p j x y : ℕ} {S F : Finset ℕ} {r : ℚ}

/-- When one nonroot remains, it has no ordinary child in the remaining
set. No root there can be used, and the only other possibility is itself. -/
theorem ado_nonroot (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (num : (adoRoots n S).card = 21)
    (price : gerRep x y (arnRatio (adoPrefix n S)))
    (tail : nerTail false 60 (kdnOutside n S false) (adoPrefix n S) 58000 j r F)
    (rest : adoRest n S = insert p (adoRoots n S)) (out : p ∉ adoRoots n S)
    (dyadic : 2^(55-j) ∣ y) (test : adoExtra j x y = true) : False := by
  have pm : p ∈ adoRest n S := by rw [rest]; exact mem_insert_self _ _
  obtain ⟨strict, bound⟩ := ado_prices D large cost at60 num price rest out
  obtain ⟨rfl, small, check⟩ := ado_extra test (nrx_lower _ _ p pm) bound
  obtain ⟨b, eq, odd⟩ := ado_odd D large cost at60 tail num pm out
  have m := (mem_sdiff.mp pm).1
  obtain ⟨po, away⟩ := mem_sdiff.mp (mem_sdiff.mp m).1
  obtain ⟨power, pr, _⟩ := crl_plain D po away
  have cover : oxsCover b adoSupport := by
    apply ado_cover D large cost at60 m eq odd
    intro q qm miss dv
    rw [rest] at qm
    rw [(mem_insert.mp qm).resolve_right miss] at dv
    exact pr.not_dvd_one ((Nat.dvd_add_right (dvd_refl _)).mp dv)
  obtain ⟨parts, _, five⟩ := ado_partition D large cost
  have sep : Disjoint S (adoRoots n S) := disjoint_left.mpr fun _ sm rm =>
    (mem_sdiff.mp (mem_filter.mp rm).1).2 sm
  have size : (S ∪ adoRoots n S).card = 26 := by
    rw [card_union_of_disjoint sep, five, num]
  have skip : p ∉ S ∪ adoRoots n S := fun h => (mem_union.mp h).elim away out
  have bal := acr_balance D large cost at60 (tail.1.trans sdiff_subset) price
  change acrM*y * (∏ q ∈ crdOutside n S \ adoPrefix n S, (crdPower n q+1)) =
    2^60*x * ∏ q ∈ crdOutside n S \ adoPrefix n S, crdPower n q at bal
  rw [parts, rest, union_insert, prod_insert skip, prod_insert skip, power] at bal
  have res := ado_one size dyadic eq (fun _ qm => ado_residue D large cost at60 qm) bal
  exact ado_none check small eq cover res strict (bound p le_rfl)

/-- The modulo-three and ratio tests leave only the roots themselves
or the roots and a single nonroot. Normalize the balance in each case. -/
theorem ado_reject_tail (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (num : (adoRoots n S).card = 21)
    (reached : zzpReached adoFinish (kdnOutside n S false)) : False := by
  obtain ⟨j, x, y, J, r, price, tail, test⟩ := reached
  rw [tail.2.1] at price
  change gerRep x y (arnRatio (adoPrefix n S)) at price
  obtain ⟨hi, cap⟩ := ado_budget D large cost at60 tail
  have inc : adoRoots n S ⊆ adoRest n S := fun _ m => (ado_root_mem D large cost at60 m).1
  have lo : 21 ≤ (adoRest n S).card := num ▸ card_le_card inc
  obtain ⟨parts, sep, five⟩ := ado_partition D large cost
  have bal := acr_balance (Y := adoPrefix n S) D large cost at60 (tail.1.trans sdiff_subset) price
  have tri := ado_big D sdiff_subset bal
  rw [parts, card_union_of_disjoint sep, five] at tri
  have crude := ado_crude D large cost at60 num price
  obtain ⟨dyadic, (⟨count, bad⟩ | ⟨count, pass⟩)⟩ := ado_remain test lo hi tri crude
  · have all := eq_of_subset_of_card_le inc (count.le.trans num.ge)
    have size : (crdOutside n S \ adoPrefix n S).card = 26 := by
      rw [parts, card_union_of_disjoint sep, five, count]
    apply bad
    refine ado_small size dyadic (lo.trans hi) cap ?_ bal
    intro q qm
    rw [parts, ←all] at qm
    exact ado_residue D large cost at60 qm
  have diff := card_sdiff_add_card_eq_card inc
  obtain ⟨p, pm⟩ := card_pos.mp (show 0 < (adoRest n S \ adoRoots n S).card by omega)
  obtain ⟨m, out⟩ := mem_sdiff.mp pm
  have rest : adoRest n S = insert p (adoRoots n S) := by
    apply (eq_of_subset_of_card_le (insert_subset m inc) ?_).symm
    rw [card_insert_of_notMem out, count, num]
  exact ado_nonroot D large cost at60 num price tail rest out dyadic pass

#print axioms ado_nonroot
#print axioms ado_reject_tail

end FiveSeedForest
