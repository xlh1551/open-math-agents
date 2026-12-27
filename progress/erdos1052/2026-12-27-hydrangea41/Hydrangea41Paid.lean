import Hydrangea41Smooth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

variable {q n : ℕ} {S : Finset ℕ}

/-- One copy per label suffices except at 19843, where the second
factor of 11 raises the price above one. -/
def hyrExp (q s : ℕ) : ℕ :=
  if q = 19843 ∧ s = 11 then 2 else
  if s ∣ q+1 then 1 else 0

theorem hyr_powers : ∀ q ∈ hyrOther, ∀ s ∈ crlLabels 41, s^hyrExp q s ∣ q+1 := by
  decide +kernel

theorem hyr_prices : ∀ q ∈ hyrOther,
    1 ≤ hlbY q * ∏ s ∈ crlLabels 41, hlpRate s ^ hyrExp q s := by
  decide +kernel

theorem hyr_min : ∀ s ∈ crlLabels 41, 1000002/1000000 ≤ hlpRate s := by
  decide +kernel

theorem hyr_small (pr : q.Prime) (hit : q ∈ hyrOther) : 1 ≤ hlpCredit q := by
  unfold hlpCredit
  apply (hyr_prices q hit).trans
  apply mul_le_mul_of_nonneg_left _ (hlb_y_pos pr.one_lt).le
  unfold hlpDebit
  apply prod_le_prod (fun s _ => pow_nonneg (zero_le_one.trans (hlp_rate s)) _)
  intro s sm
  have primes : ∀ t ∈ crlLabels 41, t.Prime := by decide
  exact pow_le_pow_right₀ (hlp_rate s)
    (((primes s sm).pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mp (hyr_powers q hit s sm))

theorem hyr_far (rem : q%6 = 1) (paid : ∃ s ∈ crlLabels 41, s ∣ q+1)
    (big : 1000000 < q+1) : 1 ≤ hlpCredit q := by
  obtain ⟨s, sm, dv⟩ := paid
  have primes : ∀ t ∈ crlLabels 41, t.Prime := by decide
  have ge : 1 ≤ (q+1).factorization s :=
    (primes s sm).factorization_pos_of_dvd (Nat.succ_ne_zero q) dv
  have lower : 1000002/1000000 ≤ hlpDebit q := by
    apply (hyr_min s sm).trans
    have step := pow_le_pow_right₀ (hlp_rate s) ge
    rw [pow_one] at step
    apply step.trans
    unfold hlpDebit
    have cmp := prod_le_prod_of_subset_of_one_le
      (f := fun t => hlpRate t ^ (q+1).factorization t) (singleton_subset_iff.mpr sm)
      (fun t _ => pow_nonneg (zero_le_one.trans (hlp_rate t)) _)
      (fun t _ _ => one_le_pow₀ (hlp_rate t))
    rwa [prod_singleton] at cmp
  unfold hlpCredit
  apply le_trans _ (mul_le_mul_of_nonneg_left lower (hlb_y_pos (by omega : 1 < q)).le)
  rw [hlbY, div_mul_eq_mul_div, one_le_div (by positivity : (0:ℚ) < q+1)]
  have lo : (1000001:ℚ) ≤ q := by exact_mod_cast (show 1000001 ≤ q by omega)
  linarith only [lo, (hlb_unit q).2]

/-- Every paid terminal outside the common selection has credit at least
one, independent of all choices in the finite search. -/
theorem hyr_paid (D : Data n S) (shape : S = crlLabels 41)
    (leaf : q ∈ arn_terminals (anchorForest n S)) (miss : q ∉ hyrKeys)
    (paid : ∃ s ∈ S, s ∣ q+1) : 1 ≤ hlpCredit q := by
  have supp := chr_support D (chr_anchor n S) leaf
  obtain ⟨pr, rem⟩ := ced_spec D ((chr_anchor n S).1 (mem_filter.mp leaf).1)
  rw [shape] at supp paid
  rcases le_or_gt (q+1) 1000000 with small|big
  · exact hyr_small pr (hyr_cover pr rem supp paid small miss)
  exact hyr_far rem paid big

#print axioms hyr_powers
#print axioms hyr_prices
#print axioms hyr_min
#print axioms hyr_small
#print axioms hyr_far
#print axioms hyr_paid

end FiveSeedForest
