import GazaniaCost

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {L : List ℕ} {q n : ℕ} {S G E : Finset ℕ} {v : ChvVector}
    {o : ℚ} {b : EybMode → ℚ}

/-- Skipping and including the next key cover every feasible continuation.
An inclusion must fit all five remaining budgets. -/
theorem gzn_split (ok : gznPossible (q::L) v o b) :
    gznPossible L v o b ∨ (gznFits v q ∧
      gznPossible L (gznSpend v q) (o * (1/flbW q)) (fun j => b j * ffwCredit j q)) := by
  obtain ⟨nd, keys, op, bp, A, sub, budget, out, bin⟩ := ok
  rw [List.toFinset_cons] at keys sub
  have more := (List.nodup_cons.mp nd).2
  have head := keys (mem_insert_self ..)
  have tail : L.toFinset ⊆ fgpKeys := fun _ h => keys (mem_insert_of_mem h)
  by_cases hit : q ∈ A
  · right
    have split (s : ℕ) (sm : s ∈ crlLabels 53) :
        (q+1).factorization s + charge (A.erase q) s ≤ fmtGet v s := by
      have cap := budget s sm
      rw [ffw_charge, ←add_sum_erase A _ hit] at cap
      rw [ffw_charge]
      exact cap
    have room := gzn_fits (v := v) (q := q) (fun s sm =>
      (Nat.le_add_right _ _).trans (split s sm))
    refine ⟨room, more, tail, mul_pos op (zero_lt_one.trans_le (gzn_inv q)),
      fun j => mul_pos (bp j) (fmt_cp j head), A.erase q, ?_, ?_, ?_, ?_⟩
    · intro p pm
      obtain ⟨ne, am⟩ := mem_erase.mp pm
      exact (mem_insert.mp (sub am)).resolve_left ne
    · intro s sm
      rw [gzn_spend v q sm]
      have le := split s sm
      omega
    · rw [mul_assoc, mul_prod_erase A (fun p => 1/flbW p) hit]
      exact out
    intro j
    rw [mul_assoc, mul_prod_erase A (ffwCredit j) hit]
    exact bin j
  left
  refine ⟨more, tail, op, bp, A, ?_, budget, out, bin⟩
  intro p pm
  exact (mem_insert.mp (sub pm)).resolve_left (fun e => hit (e ▸ pm))

theorem gzn_checks (ok : gznPossible L v o b) :
    o ≤ 1 ∧
    (∀ j, b j * gznFloor L (ffwCredit j) ≤ 1 ∧ o * b j * gznFloor L (gznJoint j) ≤ 1) ∧
    o * b .primary * gznFloor L (gznExtra .primary 53 gzn53) ≤ gzn53^v.2.2.2.1 ∧
    o * b .primary * gznFloor L (gznExtra .primary 79 gzn79) ≤ gzn79^v.2.2.2.2 :=
  ⟨gzn_outside ok, fun j => ⟨gzn_binary ok j, gzn_joint ok j⟩, gzn_cost53 ok, gzn_cost79 ok⟩

def gznRoot (v : ChvVector) (G : Finset ℕ) : Prop :=
  fmtTotal v ≤ 22 ∧ 2 * 2^fmtBits v < 3 * chvProduct 53 v ∧ G ⊆ fgpFree ∧
  gznPossible fgpPaid v (fmtOutside v G) (fun j => fmtBinary j v G)

theorem gzn_root (ok : fmtValid v G E) : gznRoot v G :=
  ⟨ok.2.2.1, ok.2.2.2.1, ok.1, gzn_start ok⟩

theorem gzn_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (ne : n.factorization 11 ≠ 2) (bad : ¬4 ∣ n.factorization 11)
    (empty : ∀ v G, ¬gznRoot v G) :
    23 ≤ oddCost S (sourceForest n S 2) :=
  fmt_exclude D large shape ne bad (fun _ _ _ ok => empty _ _ (gzn_root ok))

#print axioms gzn_split
#print axioms gzn_checks
#print axioms gzn_root
#print axioms gzn_complete

end FiveSeedForest
