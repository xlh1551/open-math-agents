import ChiveSound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

variable {g a b : Bool} {x y : ℕ}

-- Each row contains the base, its actual power and a charge paid by its shift.
def chiGood (n : ℕ) (S : Finset ℕ) (z : ℕ × ℕ × ℕ) : Prop :=
  z.1 ∈ crdOutside n S ∧ crdPower n z.1 = z.2.1 ∧ z.2.1 < 2^50 ∧ 2^z.2.2 ∣ z.2.1 + 1

theorem chi_nodup :
    ((chiEntries g a b x y).map Prod.fst).Nodup := by
  cases g <;> cases a <;> cases b <;> by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [chiEntries, hx, hy]

theorem chi_rows (L : List (ℕ × ℕ × ℕ))
    (nodup : (L.map Prod.fst).Nodup)
    (good : ∀ z ∈ L, chiGood n S z) :
    let J := (L.map Prod.fst).toFinset
    J ⊆ crdOutside n S ∧ (∀ p ∈ J, crdPower n p < 2^50) ∧
      2^(L.map fun z => z.2.2).sum ∣ (∏ p ∈ J, (crdPower n p+1)) ∧
      (∏ p ∈ J, (crdPower n p+1)) = (L.map fun z => z.2.1+1).prod ∧
      (∏ p ∈ J, crdPower n p) = (L.map fun z => z.2.1).prod := by
  induction L with
  | nil => simp
  | cons z L ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nodup
    have miss : z.1 ∉ (L.map Prod.fst).toFinset := by simpa using fresh
    obtain ⟨mem, eq, small, hit⟩ := good z (List.mem_cons_self ..)
    obtain ⟨sub, low, pay, shift, prod⟩ :=
      ih rest (fun u h => good u (List.mem_cons_of_mem _ h))
    simp only [List.map_cons, List.toFinset_cons, List.sum_cons, List.prod_cons]
    rw [prod_insert miss, prod_insert miss, eq, pow_add]
    refine ⟨insert_subset mem sub, ?_, mul_dvd_mul hit pay, ?_, ?_⟩
    · intro p h
      rcases mem_insert.mp h with rfl|pm
      · exact eq.symm ▸ small
      exact low p pm
    · rw [shift]
    · rw [prod]

theorem chi_member {p : ℕ} (mem : ∃ u v, (p,u,v) ∈ chiEntries g a b x y) :
    p ∈ ((chiEntries g a b x y).map Prod.fst).toFinset := by
  obtain ⟨u, v, hit⟩ := mem
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(p,u,v), hit, rfl⟩)

theorem chi_seven (hg : g = true) :
    7 ∈ ((chiEntries g a b x y).map Prod.fst).toFinset :=
  chi_member ⟨7, 3, by simp [chiEntries, hg]⟩

theorem chi_eleven (hx : x ≠ 0) :
    11 ∈ ((chiEntries g a b x y).map Prod.fst).toFinset :=
  chi_member ⟨x, 1, by simp [chiEntries, hx]⟩

theorem chi_seventeen (hy : y ≠ 0) :
    17 ∈ ((chiEntries g a b x y).map Prod.fst).toFinset :=
  chi_member ⟨y, 1, by simp [chiEntries, hy]⟩

#print axioms chi_nodup
#print axioms chi_rows
#print axioms chi_member
#print axioms chi_seven
#print axioms chi_eleven
#print axioms chi_seventeen

end FiveSeedForest
