import Mallow53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- P is the original selection. Both J, already taken, and A, still to
be taken from L, stay inside P. The low branch spends all the budget
at 11. The two prices include just the choices made so far. -/
def mrgPossible (b : Bool) (P : Finset ℕ) (J L : List ℕ) (h : ChvVector) (u v : ℚ) : Prop :=
  J.toFinset ⊆ P ∧ L.Nodup ∧ L.toFinset ⊆ lotAvail b ∧ 0 < u ∧ 0 < v ∧
  ∃ A : Finset ℕ, A ⊆ P ∧ A ⊆ L.toFinset ∧
    (∀ s ∈ crlLabels 53, charge A s ≤ fmtGet h s) ∧
    (b = true → charge A 11 = h.1) ∧
    u * (∏ q ∈ A, 1/lrwW q) ≤ 1 ∧
    v * (∏ q ∈ A, llpCredit q) ≤ 1

def mrgJoint (q : ℕ) : ℚ := 1/lrwW q * llpCredit q

variable {b : Bool} {P A G E : Finset ℕ} {J L : List ℕ} {h : ChvVector} {u v : ℚ}

theorem mrg_start (ok : mlwValid b h G E) (init : J.toFinset = G) :
    mrgPossible b (G ∪ E) J (lotPaidOf b) h (mlwOutside b h G) (mlwBinary h G) := by
  obtain ⟨free, paid, _, _, budget, low, out, bin⟩ := ok
  refine ⟨?_, (lot_size b).2.1, ?_, mlw_out_pos b h G, mlw_binary_pos h free,
    E, subset_union_right, paid, budget, low, out, bin⟩
  · rw [init]
    exact subset_union_left
  rw [lot_split]
  exact subset_union_left

theorem mrg_inv (q : ℕ) : 1 ≤ 1/lrwW q :=
  (one_le_div (lrw_unit q).1).mpr (lrw_unit q).2

theorem mrg_outside (ok : mrgPossible b P J L h u v) : u ≤ 1 := by
  obtain ⟨_, _, _, up, _, A, _, _, _, _, out, _⟩ := ok
  have ge : 1 ≤ ∏ q ∈ A, 1/lrwW q := one_le_prod (fun q _ => mrg_inv q)
  exact (le_mul_of_one_le_right up.le ge).trans out

theorem mrg_binary (ok : mrgPossible b P J L h u v) :
    v * gznFloor L llpCredit ≤ 1 := by
  obtain ⟨_, _, keys, _, vp, A, _, sub, _, _, _, bin⟩ := ok
  exact (mul_le_mul_of_nonneg_left
    (gzn_floor sub (fun _ hit => (mlw_cp (keys hit)).le)) vp.le).trans bin

theorem mrg_joint_bound (up : 0 < u)
    (out : u * (∏ q ∈ A, 1/lrwW q) ≤ 1)
    (bin : v * (∏ q ∈ A, llpCredit q) ≤ 1) :
    u * v * (∏ q ∈ A, mrgJoint q) ≤ 1 := by
  unfold mrgJoint
  rw [prod_mul_distrib, mul_mul_mul_comm]
  have nn : 0 ≤ u * (∏ q ∈ A, 1/lrwW q) :=
    mul_nonneg up.le (prod_nonneg (fun q _ => zero_le_one.trans (mrg_inv q)))
  exact (mul_le_of_le_one_right nn bin).trans out

theorem mrg_joint (ok : mrgPossible b P J L h u v) :
    u * v * gznFloor L mrgJoint ≤ 1 := by
  obtain ⟨_, _, keys, up, vp, A, _, sub, _, _, out, bin⟩ := ok
  have nn (q : ℕ) (hit : q ∈ L.toFinset) : 0 ≤ mrgJoint q :=
    mul_nonneg (zero_le_one.trans (mrg_inv q)) (mlw_cp (keys hit)).le
  exact (mul_le_mul_of_nonneg_left (gzn_floor sub nn) (mul_pos up vp).le).trans
    (mrg_joint_bound up out bin)

#print axioms mrg_start
#print axioms mrg_inv
#print axioms mrg_outside
#print axioms mrg_binary
#print axioms mrg_joint_bound
#print axioms mrg_joint

end FiveSeedForest
