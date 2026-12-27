import Hellebore41Rows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {q k r : ℕ}

def hlpBase (k : ℕ) : ℚ := (hlpNum k : ℚ)/1000000^5
def hlpRate (s : ℕ) : ℚ := (1000000 + (hlpP s : ℚ))/1000000
def hlpDebit (r : ℕ) : ℚ :=
  ∏ s ∈ crlLabels 41, hlpRate s ^ (r+1).factorization s

theorem hlp_rate (s : ℕ) : 1 ≤ hlpRate s := by
  unfold hlpRate
  linarith only [Nat.cast_nonneg (α := ℚ) (hlpP s)]

theorem hlp_debit (r : ℕ) : 1 ≤ hlpDebit r :=
  one_le_prod (fun s _ => one_le_pow₀ (hlp_rate s))

/-- The local test spends each label at most once even if its valuation
exceeds one. -/
theorem hlp_base_le (eq : r+1 = q*k) : hlpBase k ≤ hlpDebit r := by
  have same : hlpBase k = ∏ s ∈ crlLabels 41, (hlpFactor k s : ℚ)/1000000 := by
    rw [prod_div_distrib, prod_const, show (crlLabels 41).card = 5 by decide,
      hlpBase, hlpNum, Nat.cast_prod]
  rw [same, hlpDebit]
  apply prod_le_prod (fun _ _ => by positivity)
  intro s sm
  by_cases hit : s ∣ k
  · have pr : ∀ t ∈ crlLabels 41, t.Prime := by decide
    have dv : s ∣ r+1 := by rw [eq]; exact dvd_mul_of_dvd_right hit _
    have ge : 1 ≤ (r+1).factorization s :=
      (pr s sm).factorization_pos_of_dvd (Nat.succ_ne_zero r) dv
    have step := pow_le_pow_right₀ (hlp_rate s) ge
    rw [pow_one] at step
    rw [hlpFactor, if_pos hit, Nat.cast_add, Nat.cast_ofNat]
    exact step
  rw [hlpFactor, if_neg hit, Nat.cast_ofNat, div_self (by norm_num : (1000000:ℚ) ≠ 0)]
  exact one_le_pow₀ (hlp_rate s)

theorem hlp_single (key : q ∈ hlbKeys) (short : k ∈ hlbKs)
    (pr : r.Prime) (eq : r+1 = q*k) :
    hlbRet q ≤ hlpDebit r * hlbY r := by
  have test := hlp_test key short pr eq
  unfold hlpTest at test
  have cast :
      (hlpNum k : ℚ) * (1000000 + hlbScale r) + 1000000^5 * ((q:ℚ)*k*1000000) ≤
      (hlpNum k : ℚ) * ((q:ℚ)*k*1000000) + 1000000^5 * ((k:ℚ)*hlbScale q) := by
    exact_mod_cast test
  have edge : (r:ℚ)+1 = q*(k:ℚ) := by exact_mod_cast eq
  have aux : ((q:ℚ)-hlbC q)*k ≤ hlpBase k * ((r:ℚ)-hlbC r) := by
    unfold hlbC hlpBase
    rw [show (r:ℚ) = q*(k:ℚ)-1 by linarith only [edge]]
    linarith only [cast]
  have qp : 0 < q := by
    by_contra! bad
    rw [show q = 0 by omega, zero_mul] at eq
    omega
  apply le_trans _ (mul_le_mul_of_nonneg_right (hlp_base_le eq) (hlb_y_pos pr.one_lt).le)
  unfold hlbRet hlbY
  rw [←mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), edge]
  linarith only [mul_le_mul_of_nonneg_right aux (by positivity : (0:ℚ) ≤ q)]

/-- All single and multiple ordinary child tests are discharged. -/
theorem hlp_binary {n : ℕ} {S W : Finset ℕ}
    (D : Data n S) (shape : S = crlLabels 41) (C : chrClosed n S W) :
    (∏ q ∈ arn_terminals W, hlbY q) ≤
      (∏ r ∈ W \ arn_terminals W, hlpDebit r) * arnRatio W :=
  hlb_complete D shape C (fun r _ => hlp_debit r)
    (fun _ key _ short _ rm edge => hlp_single key short (ced_spec D (C.1 rm)).1 edge)

#print axioms hlp_rate
#print axioms hlp_debit
#print axioms hlp_base_le
#print axioms hlp_single
#print axioms hlp_binary

end FiveSeedForest
