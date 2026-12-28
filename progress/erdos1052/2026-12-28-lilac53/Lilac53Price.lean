import Lilac53Rows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {q k r : ℕ}

def llpBase (k : ℕ) : ℚ := (llpNum k : ℚ)/1000000^5
def llpRate (s : ℕ) : ℚ := (1000000 + (llpP s : ℚ))/1000000
def llpDebit (r : ℕ) : ℚ :=
  ∏ s ∈ crlLabels 53, llpRate s ^ (r+1).factorization s

theorem llp_rate (s : ℕ) : 1 ≤ llpRate s := by
  unfold llpRate
  linarith only [Nat.cast_nonneg (α := ℚ) (llpP s)]

theorem llp_debit (r : ℕ) : 1 ≤ llpDebit r :=
  one_le_prod (fun s _ => one_le_pow₀ (llp_rate s))

/-- The local test spends each label at most once even if its valuation
exceeds one. -/
theorem llp_base_le (eq : r+1 = q*k) : llpBase k ≤ llpDebit r := by
  have same : llpBase k = ∏ s ∈ crlLabels 53, (llpFactor k s : ℚ)/1000000 := by
    rw [prod_div_distrib, prod_const, show (crlLabels 53).card = 5 by decide,
      llpBase, llpNum, Nat.cast_prod]
  rw [same, llpDebit]
  apply prod_le_prod (fun _ _ => by positivity)
  intro s sm
  by_cases hit : s ∣ k
  · have pr : ∀ t ∈ crlLabels 53, t.Prime := by decide
    have dv : s ∣ r+1 := by rw [eq]; exact dvd_mul_of_dvd_right hit _
    have ge : 1 ≤ (r+1).factorization s :=
      (pr s sm).factorization_pos_of_dvd (Nat.succ_ne_zero r) dv
    have step := pow_le_pow_right₀ (llp_rate s) ge
    rw [pow_one] at step
    rw [llpFactor, if_pos hit, Nat.cast_add, Nat.cast_ofNat]
    exact step
  rw [llpFactor, if_neg hit, Nat.cast_ofNat, div_self (by norm_num : (1000000:ℚ) ≠ 0)]
  exact one_le_pow₀ (llp_rate s)

theorem llp_single (key : q ∈ llbKeys) (short : k ∈ eybKs)
    (pr : r.Prime) (eq : r+1 = q*k) :
    llbRet q ≤ llpDebit r * llbY r := by
  have test := llp_test key short pr eq
  unfold llpTest at test
  have cast :
      (llpNum k : ℚ) * (1000000 + llbScale r) + 1000000^5 * ((q:ℚ)*k*1000000) ≤
      (llpNum k : ℚ) * ((q:ℚ)*k*1000000) + 1000000^5 * ((k:ℚ)*llbScale q) := by
    exact_mod_cast test
  have edge : (r:ℚ)+1 = q*(k:ℚ) := by exact_mod_cast eq
  have aux : ((q:ℚ)-llbC q)*k ≤ llpBase k * ((r:ℚ)-llbC r) := by
    unfold llbC llpBase
    rw [show (r:ℚ) = q*(k:ℚ)-1 by linarith only [edge]]
    linarith only [cast]
  have qp : 0 < q := by
    by_contra! bad
    rw [show q = 0 by omega, zero_mul] at eq
    omega
  apply le_trans _ (mul_le_mul_of_nonneg_right (llp_base_le eq) (llb_y_pos pr.one_lt).le)
  unfold llbRet llbY
  rw [←mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), edge]
  linarith only [mul_le_mul_of_nonneg_right aux (by positivity : (0:ℚ) ≤ q)]

/-- All single and multiple ordinary child tests are discharged. -/
theorem llp_binary {n : ℕ} {S W : Finset ℕ}
    (D : Data n S) (shape : S = crlLabels 53) (C : chrClosed n S W) :
    (∏ q ∈ arn_terminals W, llbY q) ≤
      (∏ r ∈ W \ arn_terminals W, llpDebit r) * arnRatio W :=
  llb_complete D shape C (fun r _ => llp_debit r)
    (fun _ key _ short _ rm edge => llp_single key short (ced_spec D (C.1 rm)).1 edge)

#print axioms llp_rate
#print axioms llp_debit
#print axioms llp_base_le
#print axioms llp_single
#print axioms llp_binary

end FiveSeedForest
