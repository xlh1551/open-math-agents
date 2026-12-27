import FrangipaniSmooth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

variable (m : EybMode) {q n : ℕ} {S : Finset ℕ}

/-- One copy per label usually suffices. The secondary price system
requires the second 11 at 76471 and the third 17 at 78607. -/
def fgpExp (q s : ℕ) : ℕ :=
  if q = 76471 ∧ s = 11 then 2 else
  if q = 78607 ∧ s = 17 then 3 else
  if s ∣ q+1 then 1 else 0

theorem fgp_powers : ∀ q ∈ fgpOther, ∀ s ∈ crlLabels 53, s^fgpExp q s ∣ q+1 := by
  decide +kernel

theorem fgp_prices : ∀ q ∈ fgpOther,
    1 ≤ eybY m q * ∏ s ∈ crlLabels 53, ffwRate m s ^ fgpExp q s := by
  cases m <;> decide +kernel

theorem fgp_min : ∀ s ∈ crlLabels 53, 1000002/1000000 ≤ ffwRate m s := by
  cases m <;> decide +kernel

theorem fgp_small (pr : q.Prime) (hit : q ∈ fgpOther) : 1 ≤ ffwCredit m q := by
  unfold ffwCredit
  apply (fgp_prices m q hit).trans
  apply mul_le_mul_of_nonneg_left _ (eyb_y_pos m pr.one_lt).le
  unfold ffwDebit
  apply prod_le_prod (fun s _ => pow_nonneg (zero_le_one.trans (ffw_rate m s)) _)
  intro s sm
  have primes : ∀ t ∈ crlLabels 53, t.Prime := by decide
  exact pow_le_pow_right₀ (ffw_rate m s)
    (((primes s sm).pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mp (fgp_powers q hit s sm))

theorem fgp_far (rem : q%6 = 1) (paid : ∃ s ∈ crlLabels 53, s ∣ q+1)
    (big : 1000000 < q+1) : 1 ≤ ffwCredit m q := by
  obtain ⟨s, sm, dv⟩ := paid
  have primes : ∀ t ∈ crlLabels 53, t.Prime := by decide
  have ge : 1 ≤ (q+1).factorization s :=
    (primes s sm).factorization_pos_of_dvd (Nat.succ_ne_zero q) dv
  have lower : 1000002/1000000 ≤ ffwDebit m q := by
    apply (fgp_min m s sm).trans
    have step := pow_le_pow_right₀ (ffw_rate m s) ge
    rw [pow_one] at step
    apply step.trans
    unfold ffwDebit
    have cmp := prod_le_prod_of_subset_of_one_le
      (f := fun t => ffwRate m t ^ (q+1).factorization t) (singleton_subset_iff.mpr sm)
      (fun t _ => pow_nonneg (zero_le_one.trans (ffw_rate m t)) _)
      (fun t _ _ => one_le_pow₀ (ffw_rate m t))
    rwa [prod_singleton] at cmp
  unfold ffwCredit
  apply le_trans _ (mul_le_mul_of_nonneg_left lower (eyb_y_pos m (by omega : 1 < q)).le)
  rw [eybY, div_mul_eq_mul_div, one_le_div (by positivity : (0:ℚ) < q+1)]
  have lo : (1000001:ℚ) ≤ q := by exact_mod_cast (show 1000001 ≤ q by omega)
  linarith only [lo, (eyb_unit m q).2]

/-- Every paid terminal outside the common selection has credit at least
one, independent of all choices in the finite search. -/
theorem fgp_paid (D : Data n S) (shape : S = crlLabels 53)
    (leaf : q ∈ arn_terminals (anchorForest n S)) (miss : q ∉ fgpKeys)
    (paid : ∃ s ∈ S, s ∣ q+1) : 1 ≤ ffwCredit m q := by
  have supp := chr_support D (chr_anchor n S) leaf
  obtain ⟨pr, rem⟩ := ced_spec D ((chr_anchor n S).1 (mem_filter.mp leaf).1)
  rw [shape] at supp paid
  rcases le_or_gt (q+1) 1000000 with small|big
  · exact fgp_small m pr (fgp_cover pr rem supp paid small miss)
  exact fgp_far m rem paid big

#print axioms fgp_powers
#print axioms fgp_prices
#print axioms fgp_min
#print axioms fgp_small
#print axioms fgp_far
#print axioms fgp_paid

end FiveSeedForest
