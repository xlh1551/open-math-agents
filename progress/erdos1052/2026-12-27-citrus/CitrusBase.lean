import CitrusCoverage

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n : ℕ} {S : Finset ℕ}

theorem cit_prod (L : List ℕ) (nd : L.Nodup) (cap : ∀ p ∈ L, p+1 ≤ 8192) :
    (∏ p ∈ L.toFinset, citB p) = ((L.map citScale).prod : ℕ) / (1000000:ℚ)^L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨ne, rest⟩ := List.nodup_cons.mp nd
    have miss : p ∉ L.toFinset := by simpa using ne
    rw [List.toFinset_cons, prod_insert miss, ih rest (fun q h => cap q (List.mem_cons_of_mem _ h)),
      citB, if_neg (cap p (List.mem_cons_self ..)).not_gt, List.map_cons, List.prod_cons,
      Nat.cast_mul, List.length_cons, pow_succ', div_mul_div_comm]

theorem cit_baseline (_D : Data n S) : citBase S ≤ ∏ q ∈ citZ S, citB q := by
  let L := citSelect S
  have cert : L.Nodup ∧ (∀ p ∈ L, p+1 ≤ 8192) ∧
      906300 * 1000000^L.length ≤ (L.map citScale).prod * 1000000 := by
    unfold L citSelect
    split <;> decide +kernel
  rw [citZ, cit_prod L cert.1 cert.2.1, citBase, div_le_div_iff₀ (by norm_num) (by positivity)]
  exact_mod_cast cert.2.2

#print axioms cit_prod
#print axioms cit_baseline

end FiveSeedForest
