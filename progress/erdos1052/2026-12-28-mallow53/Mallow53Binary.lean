import Mallow53Outside

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {b : Bool} {T X G E : Finset ℕ}

theorem mlw_yp {q : ℕ} (hit : q ∈ lotAvail b) : 0 < llbY q :=
  llb_y_pos (mlw_keys b q hit).1

theorem mlw_cp {q : ℕ} (hit : q ∈ lotAvail b) : 0 < llpCredit q :=
  mul_pos (mlw_yp hit) (zero_lt_one.trans_le (llp_debit q))

theorem mlw_binary_pos (v : ChvVector) (sub : G ⊆ lotFreeOf b) : 0 < mlwBinary v G := by
  have allowed : G ⊆ lotAvail b := by rw [lot_split]; exact sub.trans subset_union_right
  have yp : 0 < ∏ q ∈ G, llbY q := prod_pos fun _ h => mlw_yp (allowed h)
  exact div_pos (mul_pos lot_tail_pos yp)
    (mul_pos (fmt_mu_pos .primary v) (mul_pos (fmt_ratio_pos v) (by positivity)))

theorem mlw_mu (T : Finset ℕ) :
    fmtMu .primary (chvVector T 53) = ∏ s ∈ crlLabels 53, llpRate s ^ charge T s :=
  fmt_mu .primary T

/-- The paid factors restore every charge removed in the residual budget.
The free selection has zero charge at each support label. -/
theorem mlw_charged (sub : G ⊆ lotFreeOf b) (split : X = G ∪ E) (dis : Disjoint G E)
    (budget : ∀ s : ℕ, charge X s ≤ charge T s) :
    (∏ s ∈ crlLabels 53, llpRate s ^ (charge T s - charge X s)) *
      (∏ q ∈ E, llpDebit q) = fmtMu .primary (chvVector T 53) := by
  rw [llp_product, mlw_mu, ←prod_mul_distrib]
  apply prod_congr rfl
  intro s sm
  rw [←pow_add, ←mlw_paid sub split dis sm, Nat.sub_add_cancel (budget s)]

theorem mlw_binary (sub : G ⊆ lotFreeOf b) (split : X = G ∪ E) (dis : Disjoint G E)
    (budget : ∀ s : ℕ, charge X s ≤ charge T s)
    (bound : lotTail * (∏ q ∈ X, llbY q) ≤
      (∏ s ∈ crlLabels 53, llpRate s ^ (charge T s - charge X s)) *
        (fmtRatio (chvVector T 53) * (1+1/2^30))) :
    mlwBinary (chvVector T 53) G * (∏ q ∈ E, llpCredit q) ≤ 1 := by
  have den := mul_pos (fmt_mu_pos .primary (chvVector T 53))
    (mul_pos (fmt_ratio_pos (chvVector T 53)) (by positivity : (0:ℚ) < 1+1/2^30))
  have join : (∏ q ∈ G, llbY q) * (∏ q ∈ E, llpCredit q) =
      (∏ q ∈ X, llbY q) * (∏ q ∈ E, llpDebit q) := by
    unfold llpCredit
    rw [prod_mul_distrib, ←mul_assoc, split, prod_union dis]
  rw [mlwBinary, div_mul_eq_mul_div, div_le_one den, mul_assoc, join,
    ←mul_assoc, ←mlw_charged sub split dis budget, mul_right_comm
    (∏ s ∈ crlLabels 53, llpRate s ^ (charge T s - charge X s))]
  exact mul_le_mul_of_nonneg_right bound
    (prod_nonneg fun q _ => zero_le_one.trans (llp_debit q))

#print axioms mlw_yp
#print axioms mlw_cp
#print axioms mlw_binary_pos
#print axioms mlw_mu
#print axioms mlw_charged
#print axioms mlw_binary

end FiveSeedForest
