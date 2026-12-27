import FumitoryComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- A feasible state has some subset of the remaining list whose costs fit
the available vector and whose inclusion factors meet every bound. -/
def gznPossible (L : List ℕ) (v : ChvVector) (o : ℚ) (b : EybMode → ℚ) : Prop :=
  L.Nodup ∧ L.toFinset ⊆ fgpKeys ∧ 0 < o ∧ (∀ j, 0 < b j) ∧
  ∃ A : Finset ℕ, A ⊆ L.toFinset ∧
    (∀ s ∈ crlLabels 53, charge A s ≤ fmtGet v s) ∧
    o * (∏ q ∈ A, 1/flbW q) ≤ 1 ∧
    ∀ j : EybMode, b j * (∏ q ∈ A, ffwCredit j q) ≤ 1

def gznFloor (L : List ℕ) (f : ℕ → ℚ) : ℚ := ∏ q ∈ L.toFinset, min 1 (f q)
def gznJoint (j : EybMode) (q : ℕ) : ℚ := 1/flbW q * ffwCredit j q
def gznExtra (j : EybMode) (s : ℕ) (t : ℚ) (q : ℕ) : ℚ :=
  gznJoint j q * t^(q+1).factorization s

variable {L : List ℕ} {A E G : Finset ℕ} {q : ℕ} {v : ChvVector}
    {o : ℚ} {b : EybMode → ℚ} {f : ℕ → ℚ}

theorem gzn_start (ok : fmtValid v G E) :
    gznPossible fgpPaid v (fmtOutside v G) (fun j => fmtBinary j v G) := by
  obtain ⟨gs, es, _, _, le, out, bin⟩ := ok
  exact ⟨fgp_size.2.1, subset_union_left, fmt_out_pos v G, fun j => fmt_binary_pos j v gs,
    E, es, le, out, bin⟩

theorem gzn_floor_cons (nd : (q::L).Nodup) (f : ℕ → ℚ) :
    gznFloor (q::L) f = min 1 (f q) * gznFloor L f := by
  have miss : q ∉ L.toFinset := by simpa using (List.nodup_cons.mp nd).1
  rw [gznFloor, gznFloor, List.toFinset_cons, prod_insert miss]

theorem gzn_floor (sub : A ⊆ L.toFinset) (nn : ∀ q ∈ L.toFinset, 0 ≤ f q) :
    gznFloor L f ≤ ∏ q ∈ A, f q := by
  have nonneg (q : ℕ) (h : q ∈ L.toFinset) : 0 ≤ min 1 (f q) :=
    le_min zero_le_one (nn q h)
  apply le_trans (prod_le_prod_of_subset_of_le_one sub nonneg (fun _ _ _ => min_le_left _ _))
  exact prod_le_prod (fun _ h => nonneg _ (sub h)) (fun _ _ => min_le_right _ _)

theorem gzn_inv (q : ℕ) : 1 ≤ 1/flbW q :=
  (one_le_div (flb_unit q).1).mpr (flb_unit q).2

theorem gzn_outside (ok : gznPossible L v o b) : o ≤ 1 := by
  obtain ⟨_, _, op, _, A, _, _, out, _⟩ := ok
  have ge : 1 ≤ ∏ q ∈ A, 1/flbW q := one_le_prod (fun q _ => gzn_inv q)
  exact (le_mul_of_one_le_right op.le ge).trans out

theorem gzn_binary (ok : gznPossible L v o b) (j : EybMode) :
    b j * gznFloor L (ffwCredit j) ≤ 1 := by
  obtain ⟨_, keys, _, bp, A, sub, _, _, bin⟩ := ok
  exact (mul_le_mul_of_nonneg_left
    (gzn_floor sub (fun q h => (fmt_cp j (keys h)).le)) (bp j).le).trans (bin j)

theorem gzn_joint_pos (j : EybMode) (hit : q ∈ fgpKeys) : 0 < gznJoint j q :=
  mul_pos (zero_lt_one.trans_le (gzn_inv q)) (fmt_cp j hit)

theorem gzn_joint_bound (op : 0 < o)
    (out : o * (∏ q ∈ A, 1/flbW q) ≤ 1) (j : EybMode)
    (bin : b j * (∏ q ∈ A, ffwCredit j q) ≤ 1) :
    o * b j * (∏ q ∈ A, gznJoint j q) ≤ 1 := by
  unfold gznJoint
  rw [prod_mul_distrib, mul_mul_mul_comm]
  have nn : 0 ≤ o * (∏ q ∈ A, 1/flbW q) :=
    mul_nonneg op.le (prod_nonneg (fun q _ => zero_le_one.trans (gzn_inv q)))
  exact (mul_le_of_le_one_right nn bin).trans out

theorem gzn_joint (ok : gznPossible L v o b) (j : EybMode) :
    o * b j * gznFloor L (gznJoint j) ≤ 1 := by
  obtain ⟨_, keys, op, bp, A, sub, _, out, bin⟩ := ok
  apply le_trans _ (gzn_joint_bound op out j (bin j))
  exact mul_le_mul_of_nonneg_left
    (gzn_floor sub (fun q h => (gzn_joint_pos j (keys h)).le)) (mul_pos op (bp j)).le

#print axioms gzn_start
#print axioms gzn_floor_cons
#print axioms gzn_floor
#print axioms gzn_inv
#print axioms gzn_outside
#print axioms gzn_binary
#print axioms gzn_joint_pos
#print axioms gzn_joint_bound
#print axioms gzn_joint

end FiveSeedForest
