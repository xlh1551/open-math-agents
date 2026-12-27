import CloverTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S V Z : Finset ℕ}

def clvNum (q : ℕ) := 1000000*q - chrScale false q
def clvDen (q : ℕ) := 1000000*(q+1)
def clvBase (S : Finset ℕ) : ℕ := if 41 ∈ S then 66474 else 66379

theorem clv_y (h : 1 < q) : chrY false q = (clvNum q:ℚ)/clvDen q := by
  have lo : chrScale false q ≤ 1000000*q :=
    (chr_bounds false q).trans (Nat.le_mul_of_pos_right _ (by omega))
  unfold chrY chrC clvNum clvDen
  rw [Nat.cast_sub lo]
  push_cast
  field_simp

theorem clv_prod (L : List ℕ) (nd : L.Nodup) (pr : ∀ p ∈ L, 1 < p) :
    (∏ p ∈ L.toFinset, chrY false p) =
      ((L.map clvNum).prod : ℕ) / ((L.map clvDen).prod : ℚ) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨ne, rest⟩ := List.nodup_cons.mp nd
    have miss : p ∉ L.toFinset := by simpa using ne
    rw [List.toFinset_cons, prod_insert miss, ih rest (fun q h => pr q (List.mem_cons_of_mem _ h)),
      clv_y (pr p (List.mem_cons_self ..)), List.map_cons, List.prod_cons,
      List.map_cons, List.prod_cons, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]

theorem clv_z_gt (S : Finset ℕ) (h : q ∈ clvZ S) : 1 < q := by
  have all : ∀ p ∈ clvList S, 1 < p := by
    unfold clvList citSelect
    split <;> decide +kernel
  exact all q (List.mem_toFinset.mp h)

theorem clv_table (S : Finset ℕ) :
    (clvBase S:ℚ) / 100000 ≤ ∏ p ∈ clvZ S, chrY false p := by
  let L := clvList S
  have cert : L.Nodup ∧ 0 < (L.map clvDen).prod ∧
      clvBase S * (L.map clvDen).prod ≤ (L.map clvNum).prod * 100000 := by
    unfold L clvList citSelect clvBase
    split <;> decide +kernel
  have pos : (0:ℚ) < (L.map clvDen).prod := by exact_mod_cast cert.2.1
  rw [clvZ, clv_prod L cert.1 (fun _ h => clv_z_gt S (List.mem_toFinset.mpr h)),
    div_le_div_iff₀ (by norm_num) pos]
  exact_mod_cast cert.2.2

/-- A missing small candidate may be put back into the product, even
when further small candidates are missing. This bound is uniform in both
the cost of the binary forest and the exponent of 2. -/
theorem clv_floor (D : Data n S) (C : chrClosed n S V)
    (sub : Z ⊆ clvZ S) (dis : Disjoint Z (arn_terminals V)) :
    (6619:ℚ)/10000 ≤ (∏ q ∈ Z, chrY false q) * (∏ q ∈ arn_terminals V, chrY false q) := by
  let L := arn_terminals V
  let H := L.filter fun q => q+1 ≤ 8192
  let T := L.filter fun q => ¬q+1 ≤ 8192
  have hs : H ⊆ L := filter_subset _ _
  have ts : T ⊆ L := filter_subset _ _
  have small : Z ∪ H ⊆ clvZ S := by
    intro q qm
    rcases mem_union.mp qm with z|h
    · exact sub z
    exact clv_small D C (hs h) (mem_filter.mp h).2
  have bound : (clvBase S:ℚ) / 100000 ≤ ∏ q ∈ Z ∪ H, chrY false q :=
    (clv_table S).trans (prod_le_prod_of_subset_of_le_one small
      (fun _ h => (chr_y_pos false (clv_z_gt S h)).le) (fun q _ _ => chr_y_le false q))
  have tail : 1-2*clvR S ≤ ∏ q ∈ T, chrY false q :=
    clv_tail D C ts (fun _ h => lt_of_not_ge (mem_filter.mp h).2)
  have split : (∏ q ∈ H, chrY false q) * (∏ q ∈ T, chrY false q) =
      ∏ q ∈ L, chrY false q := prod_filter_mul_prod_filter_not L _ _
  have eq : Disjoint Z H := disjoint_left.mpr (fun _ zm hm => disjoint_left.mp dis zm (hs hm))
  have start : (6619:ℚ)/10000 ≤ ((clvBase S:ℚ)/100000) * (1-2*clvR S) := by
    unfold clvBase clvR
    split <;> norm_num
  have pos : (0:ℚ) ≤ 1-2*clvR S := by unfold clvR; split <;> norm_num
  apply (start.trans (mul_le_mul bound tail pos ((by positivity : (0:ℚ) ≤ clvBase S / 100000).trans bound))).trans
  rw [prod_union eq, mul_assoc, split]

theorem clv_ratio (D : Data n S) (C : chrClosed n S V)
    (sub : Z ⊆ clvZ S) (dis : Disjoint Z (arn_terminals V)) :
    (6619:ℚ)/10000 ≤ (∏ q ∈ Z, chrY false q) * arnRatio V := by
  have one : chrL false = 1 := by norm_num [chrL, chrNum]
  have lower : (∏ q ∈ arn_terminals V, chrY false q) ≤ arnRatio V := by
    simpa only [chrFactor, one, one_pow, one_mul] using chr_weight false D C
  exact (clv_floor D C sub dis).trans (mul_le_mul_of_nonneg_left lower
    (prod_nonneg fun _ h => (chr_y_pos false (clv_z_gt S (sub h))).le))

#print axioms clv_y
#print axioms clv_prod
#print axioms clv_z_gt
#print axioms clv_table
#print axioms clv_floor
#print axioms clv_ratio

end FiveSeedForest
