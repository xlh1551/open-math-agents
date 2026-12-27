import Iberis41Outside

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {T X G E : Finset ℕ}

theorem ibs_yp {q : ℕ} (hit : q ∈ hyrKeys) : 0 < hlbY q :=
  hlb_y_pos (ibs_keys q hit).1

theorem ibs_cp {q : ℕ} (hit : q ∈ hyrKeys) : 0 < hlpCredit q :=
  mul_pos (ibs_yp hit) (zero_lt_one.trans_le (hlp_debit q))

theorem ibs_binary_pos (v : ChvVector) (sub : G ⊆ hyrFree) : 0 < ibsBinary v G := by
  have yp : 0 < ∏ q ∈ G, hlbY q :=
    prod_pos fun _ h => ibs_yp (mem_union.mpr (Or.inr (sub h)))
  exact div_pos (mul_pos (hyr_tail_pos) yp)
    (mul_pos (ibs_mu_pos v) (mul_pos (ibs_ratio_pos v) (by positivity)))

/-- Move all selected label charges to the terminal factors. This gives
one constant multiplicative update for each selected paid key. -/
theorem ibs_charged (budget : ∀ s : ℕ, charge X s ≤ charge T s) :
    (∏ s ∈ crlLabels 41, hlpRate s ^ (charge T s - charge X s)) *
      (∏ q ∈ X, hlpDebit q) = ibsMu (chvVector T 41) := by
  rw [hlp_product, ibs_mu, ←prod_mul_distrib]
  apply prod_congr rfl
  intro s _
  rw [←pow_add, Nat.sub_add_cancel (budget s)]

theorem ibs_credit (sub : X ⊆ hyrKeys) (split : X = G ∪ E) (dis : Disjoint G E) :
    (∏ q ∈ G, hlbY q) * (∏ q ∈ E, hlpCredit q) ≤
      (∏ q ∈ X, hlbY q) * (∏ q ∈ X, hlpDebit q) := by
  have gsub : G ⊆ hyrKeys := (show G ⊆ X by rw [split]; exact subset_union_left).trans sub
  have esub : E ⊆ hyrKeys := (show E ⊆ X by rw [split]; exact subset_union_right).trans sub
  have gain : (∏ q ∈ G, hlbY q) ≤ ∏ q ∈ G, hlpCredit q :=
    prod_le_prod (fun q h => (ibs_yp (gsub h)).le)
      (fun q h => le_mul_of_one_le_right (ibs_yp (gsub h)).le (hlp_debit q))
  rw [←prod_mul_distrib, split, prod_union dis]
  exact mul_le_mul_of_nonneg_right gain (prod_nonneg fun _ h => (ibs_cp (esub h)).le)

theorem ibs_binary (sub : X ⊆ hyrKeys) (split : X = G ∪ E) (dis : Disjoint G E)
    (budget : ∀ s : ℕ, charge X s ≤ charge T s)
    (bound : hyrTail * (∏ q ∈ X, hlbY q) ≤
      (∏ s ∈ crlLabels 41, hlpRate s ^ (charge T s - charge X s)) *
        (ibsRatio (chvVector T 41) * (1+1/2^30))) :
    ibsBinary (chvVector T 41) G * (∏ q ∈ E, hlpCredit q) ≤ 1 := by
  have den := mul_pos (ibs_mu_pos (chvVector T 41)) (mul_pos (ibs_ratio_pos (chvVector T 41))
    (by positivity : (0:ℚ) < 1+1/2^30))
  rw [ibsBinary, div_mul_eq_mul_div, div_le_one den, mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (ibs_credit sub split dis) (hyr_tail_pos).le)
  rw [←mul_assoc, ←ibs_charged budget, mul_right_comm
    (∏ s ∈ crlLabels 41, hlpRate s ^ (charge T s - charge X s))]
  exact mul_le_mul_of_nonneg_right bound
    (prod_nonneg fun q _ => zero_le_one.trans (hlp_debit q))

#print axioms ibs_yp
#print axioms ibs_cp
#print axioms ibs_binary_pos
#print axioms ibs_charged
#print axioms ibs_credit
#print axioms ibs_binary

end FiveSeedForest
