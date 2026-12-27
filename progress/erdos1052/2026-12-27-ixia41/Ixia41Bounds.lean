import Iberis41Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- A feasible state has some subset of the remaining list whose costs fit
the available vector and whose inclusion factors meet every bound. -/
def ixbPossible (L : List ℕ) (v : ChvVector) (o : ℚ) (b : ℚ) : Prop :=
  L.Nodup ∧ L.toFinset ⊆ hyrKeys ∧ 0 < o ∧ 0 < b ∧
  ∃ A : Finset ℕ, A ⊆ L.toFinset ∧
    (∀ s ∈ crlLabels 41, charge A s ≤ ibsGet v s) ∧
    o * (∏ q ∈ A, 1/hbwW q) ≤ 1 ∧
    b * (∏ q ∈ A, hlpCredit q) ≤ 1

def ixbFloor (L : List ℕ) (f : ℕ → ℚ) : ℚ := ∏ q ∈ L.toFinset, min 1 (f q)
def ixbJoint (q : ℕ) : ℚ := 1/hbwW q * hlpCredit q
def ixbExtra (s : ℕ) (t : ℚ) (q : ℕ) : ℚ :=
  ixbJoint q * t^(q+1).factorization s

variable {L : List ℕ} {A E G : Finset ℕ} {q : ℕ} {v : ChvVector}
    {o : ℚ} {b : ℚ} {f : ℕ → ℚ}

theorem ixb_start (ok : ibsValid v G E) :
    ixbPossible hyrPaid v (ibsOutside v G) (ibsBinary v G) := by
  obtain ⟨gs, es, _, _, le, out, bin⟩ := ok
  exact ⟨hyr_size.2.1, subset_union_left, ibs_out_pos v G, ibs_binary_pos v gs,
    E, es, le, out, bin⟩

theorem ixb_floor_cons (nd : (q::L).Nodup) (f : ℕ → ℚ) :
    ixbFloor (q::L) f = min 1 (f q) * ixbFloor L f := by
  have miss : q ∉ L.toFinset := by simpa using (List.nodup_cons.mp nd).1
  rw [ixbFloor, ixbFloor, List.toFinset_cons, prod_insert miss]

theorem ixb_floor (sub : A ⊆ L.toFinset) (nn : ∀ q ∈ L.toFinset, 0 ≤ f q) :
    ixbFloor L f ≤ ∏ q ∈ A, f q := by
  have nonneg (q : ℕ) (h : q ∈ L.toFinset) : 0 ≤ min 1 (f q) :=
    le_min zero_le_one (nn q h)
  apply le_trans (prod_le_prod_of_subset_of_le_one sub nonneg (fun _ _ _ => min_le_left _ _))
  exact prod_le_prod (fun _ h => nonneg _ (sub h)) (fun _ _ => min_le_right _ _)

theorem ixb_inv (q : ℕ) : 1 ≤ 1/hbwW q :=
  (one_le_div (hbw_unit q).1).mpr (hbw_unit q).2

theorem ixb_outside (ok : ixbPossible L v o b) : o ≤ 1 := by
  obtain ⟨_, _, op, _, A, _, _, out, _⟩ := ok
  have ge : 1 ≤ ∏ q ∈ A, 1/hbwW q := one_le_prod (fun q _ => ixb_inv q)
  exact (le_mul_of_one_le_right op.le ge).trans out

theorem ixb_binary (ok : ixbPossible L v o b) :
    b * ixbFloor L hlpCredit ≤ 1 := by
  obtain ⟨_, keys, _, bp, A, sub, _, _, bin⟩ := ok
  exact (mul_le_mul_of_nonneg_left
    (ixb_floor sub (fun q h => (ibs_cp (keys h)).le)) bp.le).trans bin

theorem ixb_joint_pos (hit : q ∈ hyrKeys) : 0 < ixbJoint q :=
  mul_pos (zero_lt_one.trans_le (ixb_inv q)) (ibs_cp hit)

theorem ixb_joint_bound (op : 0 < o)
    (out : o * (∏ q ∈ A, 1/hbwW q) ≤ 1)
    (bin : b * (∏ q ∈ A, hlpCredit q) ≤ 1) :
    o * b * (∏ q ∈ A, ixbJoint q) ≤ 1 := by
  unfold ixbJoint
  rw [prod_mul_distrib, mul_mul_mul_comm]
  have nn : 0 ≤ o * (∏ q ∈ A, 1/hbwW q) :=
    mul_nonneg op.le (prod_nonneg (fun q _ => zero_le_one.trans (ixb_inv q)))
  exact (mul_le_of_le_one_right nn bin).trans out

theorem ixb_joint (ok : ixbPossible L v o b) :
    o * b * ixbFloor L ixbJoint ≤ 1 := by
  obtain ⟨_, keys, op, bp, A, sub, _, out, bin⟩ := ok
  apply le_trans _ (ixb_joint_bound op out bin)
  exact mul_le_mul_of_nonneg_left
    (ixb_floor sub (fun q h => (ixb_joint_pos (keys h)).le)) (mul_pos op bp).le

#print axioms ixb_start
#print axioms ixb_floor_cons
#print axioms ixb_floor
#print axioms ixb_inv
#print axioms ixb_outside
#print axioms ixb_binary
#print axioms ixb_joint_pos
#print axioms ixb_joint_bound
#print axioms ixb_joint

end FiveSeedForest
