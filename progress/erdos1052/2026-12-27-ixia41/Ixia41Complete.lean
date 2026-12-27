import Ixia41Cost

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {L : List ℕ} {q n : ℕ} {S G E : Finset ℕ} {v : ChvVector}
    {o : ℚ} {b : ℚ}

/-- Skipping and including the next key cover every feasible continuation.
An inclusion must fit all five remaining budgets. -/
theorem ixb_split (ok : ixbPossible (q::L) v o b) :
    ixbPossible L v o b ∨ (ixbFits v q ∧
      ixbPossible L (ixbSpend v q) (o * (1/hbwW q)) (b * hlpCredit q)) := by
  obtain ⟨nd, keys, op, bp, A, sub, budget, out, bin⟩ := ok
  rw [List.toFinset_cons] at keys sub
  have more := (List.nodup_cons.mp nd).2
  have head := keys (mem_insert_self ..)
  have tail : L.toFinset ⊆ hyrKeys := fun _ h => keys (mem_insert_of_mem h)
  by_cases hit : q ∈ A
  · right
    have split (s : ℕ) (sm : s ∈ crlLabels 41) :
        (q+1).factorization s + charge (A.erase q) s ≤ ibsGet v s := by
      have cap := budget s sm
      rw [hlp_charge, ←add_sum_erase A _ hit] at cap
      rw [hlp_charge]
      exact cap
    have room := ixb_fits (v := v) (q := q) (fun s sm =>
      (Nat.le_add_right _ _).trans (split s sm))
    refine ⟨room, more, tail, mul_pos op (zero_lt_one.trans_le (ixb_inv q)),
      mul_pos bp (ibs_cp head), A.erase q, ?_, ?_, ?_, ?_⟩
    · intro p pm
      obtain ⟨ne, am⟩ := mem_erase.mp pm
      exact (mem_insert.mp (sub am)).resolve_left ne
    · intro s sm
      rw [ixb_spend v q sm]
      have le := split s sm
      omega
    · rw [mul_assoc, mul_prod_erase A (fun p => 1/hbwW p) hit]
      exact out
    rw [mul_assoc, mul_prod_erase A hlpCredit hit]
    exact bin
  left
  refine ⟨more, tail, op, bp, A, ?_, budget, out, bin⟩
  intro p pm
  exact (mem_insert.mp (sub pm)).resolve_left (fun e => hit (e ▸ pm))

theorem ixb_checks (ok : ixbPossible L v o b) :
    o ≤ 1 ∧
    (b * ixbFloor L hlpCredit ≤ 1 ∧ o * b * ixbFloor L ixbJoint ≤ 1) ∧
    o * b * ixbFloor L (ixbExtra 41 ixb41) ≤ ixb41^v.2.2.2.1 ∧
    o * b * ixbFloor L (ixbExtra 79 ixb79) ≤ ixb79^v.2.2.2.2 :=
  ⟨ixb_outside ok, ⟨ixb_binary ok, ixb_joint ok⟩, ixb_cost41 ok, ixb_cost79 ok⟩

def ixbRoot (v : ChvVector) (G : Finset ℕ) : Prop :=
  ibsTotal v ≤ 13 ∧ 2 * 2^ibsBits v < 3 * chvProduct 41 v ∧ G ⊆ hyrFree ∧
  ixbPossible hyrPaid v (ibsOutside v G) (ibsBinary v G)

theorem ixb_root (ok : ibsValid v G E) : ixbRoot v G :=
  ⟨ok.2.2.1, ok.2.2.2.1, ok.1, ixb_start ok⟩

theorem ixb_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 41)
    (empty : ∀ v G, ¬ixbRoot v G) :
    14 ≤ oddCost S (sourceForest n S 2) :=
  ibs_exclude D large shape (fun _ _ _ ok => empty _ _ (ixb_root ok))

#print axioms ixb_split
#print axioms ixb_checks
#print axioms ixb_root
#print axioms ixb_complete

end FiveSeedForest
