import ChiveRows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

variable {g a b : Bool} {p : ℕ}

-- Zero denotes a power left in the large tail.
noncomputable def chiPick (n p : ℕ) : ℕ :=
  if crdPower n p < 2^50 then crdPower n p else 0

theorem chi_nonzero (mem : p ∈ crdOutside n S) (low : crdPower n p < 2^50) :
    chiPick n p ≠ 0 := by
  rw [chiPick, if_pos low]
  exact (crd_pos n mem).ne'

theorem chi_pick (mem : p ∈ crdOutside n S) (hit : chiPick n p ≠ 0) :
    chiGood n S (p, chiPick n p, 1) := by
  have low : crdPower n p < 2^50 := by
    by_contra high
    exact hit (by rw [chiPick, if_neg high])
  rw [chiPick, if_pos low]
  exact ⟨mem, rfl, low, even_iff_two_dvd.mp (crd_odd mem).add_one⟩

theorem chi_values (D : Data n S)
    (ha : a = true ↔ ¬4 ∣ n.factorization 11)
    (hb : b = true ↔ ¬8 ∣ n.factorization 17) :
    chiPick n 11 ∈ chiX a ∧ chiPick n 17 ∈ chiY b := by
  have m11 : 11 ∈ S := by rcases D.shape with h|h <;> rw [h] <;> decide
  have m17 : 17 ∈ S := by rcases D.shape with h|h <;> rw [h] <;> decide
  constructor
  · by_cases low : crdPower n 11 < 2^50
    · have hit := (chc_small D ha hb m11 low).resolve_right (fun h => (by decide : 11 ≠ 17) h.1)
      rw [chiPick, if_pos low, chiX, if_pos hit.2]
      exact List.mem_cons_of_mem _ (chc_small11 D (ha.mp hit.2) low)
    rw [chiPick, if_neg low]
    cases a <;> decide
  by_cases low : crdPower n 17 < 2^50
  · have hit := (chc_small D ha hb m17 low).resolve_left (fun h => (by decide : 17 ≠ 11) h.1)
    rw [chiPick, if_pos low, chiY, if_pos hit.2]
    exact List.mem_cons_of_mem _ (chc_small17 D (hb.mp hit.2) low)
  rw [chiPick, if_neg low]
  cases b <;> decide

theorem chi_entries (D : Data n S)
    (hg : g = true ↔ 7 ∈ crdOutside n S)
    (ha : a = true ↔ ¬4 ∣ n.factorization 11)
    (hb : b = true ↔ ¬8 ∣ n.factorization 17) :
    ∀ z ∈ chiEntries g a b (chiPick n 11) (chiPick n 17), chiGood n S z := by
  intro z h
  simp only [chiEntries, List.mem_append, or_assoc] at h
  rcases h with h|h|h|h|h
  · by_cases eq : g = true
    · simp only [if_pos eq, List.mem_singleton] at h
      subst z
      have m := hg.mp eq
      exact ⟨m, (crl_plain D m (outside_actual D (by decide))).1, by decide, by decide⟩
    simp [eq] at h
  · by_cases eq : a = true
    · obtain ⟨_, m61, m31, x61, x31, _⟩ := ctn_chain D (ha.mp eq)
      simp only [if_pos eq, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl
      · exact ⟨m31, x31, by decide, by decide⟩
      exact ⟨m61, x61, by decide, by decide⟩
    simp [eq] at h
  · by_cases eq : b = true
    · obtain ⟨_, _, m157, m41761, _, x157, x41761, _⟩ := chc_chain D (hb.mp eq)
      simp only [if_pos eq, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl
      · exact ⟨m157, x157, by decide, by decide⟩
      exact ⟨m41761, x41761, by decide, by decide⟩
    simp [eq] at h
  · by_cases eq : chiPick n 11 = 0
    · simp [eq] at h
    simp only [if_neg eq, List.mem_singleton] at h
    subst z
    exact chi_pick (crd_cover D (by rcases D.shape with e|e <;> rw [e] <;> decide)) eq
  by_cases eq : chiPick n 17 = 0
  · simp [eq] at h
  simp only [if_neg eq, List.mem_singleton] at h
  subst z
  exact chi_pick (crd_cover D (by rcases D.shape with e|e <;> rw [e] <;> decide)) eq

#print axioms chi_nonzero
#print axioms chi_pick
#print axioms chi_values
#print axioms chi_entries

end FiveSeedForest
