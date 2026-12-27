import FumitoryOutside

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable (j : EybMode) {T X G E : Finset ℕ}

theorem fmt_yp {q : ℕ} (hit : q ∈ fgpKeys) : 0 < eybY j q :=
  eyb_y_pos j (fmt_keys q hit).1

theorem fmt_cp {q : ℕ} (hit : q ∈ fgpKeys) : 0 < ffwCredit j q :=
  mul_pos (fmt_yp j hit) (zero_lt_one.trans_le (ffw_debit j q))

theorem fmt_binary_pos (v : ChvVector) (sub : G ⊆ fgpFree) : 0 < fmtBinary j v G := by
  have yp : 0 < ∏ q ∈ G, eybY j q :=
    prod_pos fun _ h => fmt_yp j (mem_union.mpr (Or.inr (sub h)))
  exact div_pos (mul_pos (fgp_tail_pos j) yp)
    (mul_pos (fmt_mu_pos j v) (mul_pos (fmt_ratio_pos v) (by positivity)))

/-- Move all selected label charges to the terminal factors. This gives
one constant multiplicative update for each selected paid key. -/
theorem fmt_charged (budget : ∀ s : ℕ, charge X s ≤ charge T s) :
    (∏ s ∈ crlLabels 53, ffwRate j s ^ (charge T s - charge X s)) *
      (∏ q ∈ X, ffwDebit j q) = fmtMu j (chvVector T 53) := by
  rw [ffw_product, fmt_mu, ←prod_mul_distrib]
  apply prod_congr rfl
  intro s _
  rw [←pow_add, Nat.sub_add_cancel (budget s)]

theorem fmt_credit (sub : X ⊆ fgpKeys) (split : X = G ∪ E) (dis : Disjoint G E) :
    (∏ q ∈ G, eybY j q) * (∏ q ∈ E, ffwCredit j q) ≤
      (∏ q ∈ X, eybY j q) * (∏ q ∈ X, ffwDebit j q) := by
  have gsub : G ⊆ fgpKeys := (show G ⊆ X by rw [split]; exact subset_union_left).trans sub
  have esub : E ⊆ fgpKeys := (show E ⊆ X by rw [split]; exact subset_union_right).trans sub
  have gain : (∏ q ∈ G, eybY j q) ≤ ∏ q ∈ G, ffwCredit j q :=
    prod_le_prod (fun q h => (fmt_yp j (gsub h)).le)
      (fun q h => le_mul_of_one_le_right (fmt_yp j (gsub h)).le (ffw_debit j q))
  rw [←prod_mul_distrib, split, prod_union dis]
  exact mul_le_mul_of_nonneg_right gain (prod_nonneg fun _ h => (fmt_cp j (esub h)).le)

theorem fmt_binary (sub : X ⊆ fgpKeys) (split : X = G ∪ E) (dis : Disjoint G E)
    (budget : ∀ s : ℕ, charge X s ≤ charge T s)
    (bound : fgpTail j * (∏ q ∈ X, eybY j q) ≤
      (∏ s ∈ crlLabels 53, ffwRate j s ^ (charge T s - charge X s)) *
        (fmtRatio (chvVector T 53) * (1+1/2^30))) :
    fmtBinary j (chvVector T 53) G * (∏ q ∈ E, ffwCredit j q) ≤ 1 := by
  have den := mul_pos (fmt_mu_pos j (chvVector T 53)) (mul_pos (fmt_ratio_pos (chvVector T 53))
    (by positivity : (0:ℚ) < 1+1/2^30))
  rw [fmtBinary, div_mul_eq_mul_div, div_le_one den, mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (fmt_credit j sub split dis) (fgp_tail_pos j).le)
  rw [←mul_assoc, ←fmt_charged j budget, mul_right_comm
    (∏ s ∈ crlLabels 53, ffwRate j s ^ (charge T s - charge X s))]
  exact mul_le_mul_of_nonneg_right bound
    (prod_nonneg fun q _ => zero_le_one.trans (ffw_debit j q))

#print axioms fmt_yp
#print axioms fmt_cp
#print axioms fmt_binary_pos
#print axioms fmt_charged
#print axioms fmt_credit
#print axioms fmt_binary

end FiveSeedForest
