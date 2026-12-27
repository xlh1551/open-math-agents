import ComfreyLists

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

theorem cmy_prod (L : List ℕ) (nd : L.Nodup) (cap : ∀ p ∈ L, p+1 ≤ 8192) :
    (∏ p ∈ L.toFinset, cmyB p) = ((L.map cmyScale).prod : ℕ) / (1000000:ℚ)^L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨ne, rest⟩ := List.nodup_cons.mp nd
    have miss : p ∉ L.toFinset := by simpa using ne
    rw [List.toFinset_cons, prod_insert miss, ih rest (fun q h => cap q (List.mem_cons_of_mem _ h)),
      cmyB, if_neg (cap p (List.mem_cons_self ..)).not_gt, List.map_cons, List.prod_cons,
      Nat.cast_mul, List.length_cons, pow_succ', div_mul_div_comm]

theorem cmy_baseline (_D : Data n S) (a : Bool) :
    cmyBase a ≤ ∏ q ∈ cmyZ S a, cmyB q := by
  let L := (citSelect S).filter fun q => decide (a = true → q ≠ 241 ∧ q ≠ 967)
  have eq : cmyZ S a = L.toFinset := by
    ext q
    simp only [cmyZ, citZ, L, mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  have cert : L.Nodup ∧ (∀ p ∈ L, p+1 ≤ 8192) ∧
      cmyNum a * 1000000^L.length ≤ (L.map cmyScale).prod * 1000000 := by
    unfold L citSelect
    split <;> cases a <;> decide +kernel
  rw [eq, cmy_prod L cert.1 cert.2.1, cmyBase, div_le_div_iff₀ (by norm_num) (by positivity)]
  exact_mod_cast cert.2.2

#print axioms cmy_prod
#print axioms cmy_baseline

end FiveSeedForest
