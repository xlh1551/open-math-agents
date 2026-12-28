import Lotus53Keys

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

variable {q n : ℕ} {S : Finset ℕ}

/-- Each dividing label is used only once in this finite check. -/
def lotExp (q s : ℕ) : ℕ := if s ∣ q+1 then 1 else 0

theorem lot_powers : ∀ q ∈ lotOther, ∀ s ∈ crlLabels 53, s^lotExp q s ∣ q+1 := by
  decide +kernel

theorem lot_prices : ∀ q ∈ lotOther,
    1 ≤ llbY q * ∏ s ∈ crlLabels 53, llpRate s ^ lotExp q s := by
  decide +kernel

theorem lot_min : ∀ s ∈ crlLabels 53, 1000002/1000000 ≤ llpRate s := by
  decide +kernel

theorem lot_small (pr : q.Prime) (hit : q ∈ lotOther) : 1 ≤ llpCredit q := by
  unfold llpCredit
  apply (lot_prices q hit).trans
  apply mul_le_mul_of_nonneg_left _ (llb_y_pos pr.one_lt).le
  unfold llpDebit
  apply prod_le_prod (fun s _ => pow_nonneg (zero_le_one.trans (llp_rate s)) _)
  intro s sm
  have primes : ∀ t ∈ crlLabels 53, t.Prime := by decide
  exact pow_le_pow_right₀ (llp_rate s)
    (((primes s sm).pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mp (lot_powers q hit s sm))

theorem lot_far (rem : q%6 = 1) (paid : ∃ s ∈ crlLabels 53, s ∣ q+1)
    (big : 1000000 < q+1) : 1 ≤ llpCredit q := by
  obtain ⟨s, sm, dv⟩ := paid
  have primes : ∀ t ∈ crlLabels 53, t.Prime := by decide
  have ge : 1 ≤ (q+1).factorization s :=
    (primes s sm).factorization_pos_of_dvd (Nat.succ_ne_zero q) dv
  have lower : 1000002/1000000 ≤ llpDebit q := by
    apply (lot_min s sm).trans
    have step := pow_le_pow_right₀ (llp_rate s) ge
    rw [pow_one] at step
    apply step.trans
    unfold llpDebit
    have cmp := prod_le_prod_of_subset_of_one_le
      (f := fun t => llpRate t ^ (q+1).factorization t) (singleton_subset_iff.mpr sm)
      (fun t _ => pow_nonneg (zero_le_one.trans (llp_rate t)) _)
      (fun t _ _ => one_le_pow₀ (llp_rate t))
    rwa [prod_singleton] at cmp
  unfold llpCredit
  apply le_trans _ (mul_le_mul_of_nonneg_left lower (llb_y_pos (by omega : 1 < q)).le)
  rw [llbY, div_mul_eq_mul_div, one_le_div (by positivity : (0:ℚ) < q+1)]
  have lo : (1000001:ℚ) ≤ q := by exact_mod_cast (show 1000001 ≤ q by omega)
  linarith only [lo, (llb_unit q).2]

/-- Every paid terminal outside the common selection has credit at least
one, independent of all choices in the finite search. -/
theorem lot_paid (D : Data n S) (shape : S = crlLabels 53)
    (leaf : q ∈ arn_terminals (anchorForest n S)) (miss : q ∉ lotKeys)
    (paid : ∃ s ∈ S, s ∣ q+1) : 1 ≤ llpCredit q := by
  have supp := chr_support D (chr_anchor n S) leaf
  obtain ⟨pr, rem⟩ := ced_spec D ((chr_anchor n S).1 (mem_filter.mp leaf).1)
  rw [shape] at supp paid
  rcases le_or_gt (q+1) 1000000 with small|big
  · exact lot_small pr (lot_cover pr rem supp paid small miss)
  exact lot_far rem paid big

#print axioms lot_powers
#print axioms lot_prices
#print axioms lot_min
#print axioms lot_small
#print axioms lot_far
#print axioms lot_paid

end FiveSeedForest
