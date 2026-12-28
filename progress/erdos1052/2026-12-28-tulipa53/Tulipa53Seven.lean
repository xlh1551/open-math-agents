import Tulipa53Price

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n q : ℕ} {S : Finset ℕ}

def tulKeys (b : Bool) : Finset ℕ :=
  if b then insert 13567 tlxU.toFinset else tlxU.toFinset

def tulSpare (b : Bool) (s : ℕ) : ℕ :=
  if s = 17 then 1 else if s = 53 ∧ b = false then 1 else 0

theorem tul_spent (b : Bool) :
    43 ∈ tulKeys b ∧ ∀ s ∈ crlLabels 53,
      s ^ (fmtGet tmxH50.1 s - tulSpare b s) ∣ ∏ q ∈ tulKeys b, (q+1) := by
  cases b <;> decide +kernel

theorem tul_debit (b : Bool) :
    (∏ s ∈ crlLabels 53, llpRate s ^ (fmtGet tmxH50.1 s - charge (tulKeys b) s)) ≤
      ∏ s ∈ crlLabels 53, llpRate s ^ tulSpare b s := by
  have pr : ∀ p ∈ crlLabels 53, p.Prime := by decide
  have pos : 0 < ∏ q ∈ tulKeys b, (q+1) := prod_pos (fun _ _ => Nat.succ_pos _)
  apply prod_le_prod (fun s _ => pow_nonneg (zero_le_one.trans (llp_rate s)) _)
  intro s sm
  have le : fmtGet tmxH50.1 s - tulSpare b s ≤ charge (tulKeys b) s :=
    ((pr s sm).pow_dvd_iff_le_factorization pos.ne').mp ((tul_spent b).2 s sm)
  exact pow_le_pow_right₀ (llp_rate s) (by omega)

theorem tul_gap (b : Bool) :
    (∏ s ∈ crlLabels 53, llpRate s ^ tulSpare b s) * (fmtRatio tmxH50.1 * (1+1/2^30)) <
      (43 : ℚ)/(43+1) * ((∏ p ∈ (tulKeys b).erase 43, llbY p) * lotTail) := by
  cases b <;> decide +kernel

/-- No ordinary parent can pay a factor already supplied by the binary seed. -/
theorem tul_root (D : Data n S) (qm : q ∈ anchorForest n S)
    (hit : q ∣ 2^padicValNat 2 n+1) : ∀ r ∈ anchorForest n S, ¬q ∣ r+1 := by
  intro r rm dv
  have sub : forest (ordinary n S) (2^padicValNat 2 n+1) ⊆ ordinary n S := filter_subset _ _
  have inside : r ∈ forest (ordinary n S) (2^padicValNat 2 n+1) := by
    have h : r ∈ sourceForest n S 2 := mem_of_mem_erase rm
    unfold sourceForest at h
    rw [canopy_seed] at h
    exact h
  exact arn_no_edge D (seed_shiftProduct_dvd D (dvd_refl _) sub) hit inside
    ⟨sub inside, mem_of_mem_erase ((chr_anchor n S).1 qm), dv⟩

/-- If 7 divides the original dyadic exponent, the mandatory terminal 43
is a root. Its exact price contradicts both possible high masks. -/
theorem tul_seven (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    ¬7 ∣ padicValNat 2 n := by
  intro bad
  have hit : 43 ∣ 2^padicValNat 2 n+1 :=
    (by decide : 43 ∣ 2^7+1).trans (aty_lift (arn_start D).odd bad)
  have shape := (scl_equality D large cost).1
  obtain ⟨_, vector, keys⟩ := (trx_complete D large cost).2 at60
  change chvVector (sourceForest n S 2) 53 = tmxH50.1 at vector
  obtain ⟨b, eq⟩ : ∃ b : Bool, lotChosen n S = tulKeys b :=
    keys.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  have sel : 43 ∈ lotChosen n S := by rw [eq]; exact (tul_spent b).1
  have price := tul_price D shape sel (tul_root D (lot_inside n S sel) hit)
  have upper : arnRatio (anchorForest n S) ≤ fmtRatio tmxH50.1 * (1+1/2^30) := by
    rw [←vector, (mlw_index D shape).2.2]
    exact (eut_binary D large).2
  have labels : (∏ s ∈ crlLabels 53, llpRate s ^ (charge (sourceForest n S 2) s -
      charge (tulKeys b) s)) ≤ ∏ s ∈ crlLabels 53, llpRate s ^ tulSpare b s := by
    apply le_trans _ (tul_debit b)
    apply le_of_eq
    apply prod_congr rfl
    intro s sm
    rw [←vector, fmt_get _ sm]
  rw [eq] at price
  exact (tul_gap b).not_ge (price.trans (mul_le_mul labels upper
    (prod_nonneg fun _ _ => by positivity)
    (prod_nonneg fun s _ => pow_nonneg (zero_le_one.trans (llp_rate s)) _)))

theorem tul_raise (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (seven : 7 ∣ padicValNat 2 n) :
    61 ≤ kdnM n S := by
  have lower := thl_complete D large cost
  by_contra! upper
  exact tul_seven D large cost (by omega) seven

#print axioms tul_spent
#print axioms tul_debit
#print axioms tul_gap
#print axioms tul_root
#print axioms tul_seven
#print axioms tul_raise

end FiveSeedForest
