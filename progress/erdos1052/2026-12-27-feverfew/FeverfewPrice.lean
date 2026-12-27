import FeverfewRows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable (m : EybMode) {q k r : ℕ}

def ffwBase (m : EybMode) (k : ℕ) : ℚ := (ffwNum m k : ℚ)/1000000^5
def ffwRate (m : EybMode) (s : ℕ) : ℚ := (1000000 + (ffwP m s : ℚ))/1000000
def ffwDebit (m : EybMode) (r : ℕ) : ℚ :=
  ∏ s ∈ crlLabels 53, ffwRate m s ^ (r+1).factorization s

theorem ffw_rate (s : ℕ) : 1 ≤ ffwRate m s := by
  unfold ffwRate
  linarith only [Nat.cast_nonneg (α := ℚ) (ffwP m s)]

theorem ffw_debit (r : ℕ) : 1 ≤ ffwDebit m r :=
  one_le_prod (fun s _ => one_le_pow₀ (ffw_rate m s))

/-- The local test spends each label at most once even if its valuation
exceeds one. -/
theorem ffw_base_le (eq : r+1 = q*k) : ffwBase m k ≤ ffwDebit m r := by
  have same : ffwBase m k = ∏ s ∈ crlLabels 53, (ffwFactor m k s : ℚ)/1000000 := by
    rw [prod_div_distrib, prod_const, show (crlLabels 53).card = 5 by decide,
      ffwBase, ffwNum, Nat.cast_prod]
  rw [same, ffwDebit]
  apply prod_le_prod (fun _ _ => by positivity)
  intro s sm
  by_cases hit : s ∣ k
  · have pr : ∀ t ∈ crlLabels 53, t.Prime := by decide
    have dv : s ∣ r+1 := by rw [eq]; exact dvd_mul_of_dvd_right hit _
    have ge : 1 ≤ (r+1).factorization s :=
      (pr s sm).factorization_pos_of_dvd (Nat.succ_ne_zero r) dv
    have step := pow_le_pow_right₀ (ffw_rate m s) ge
    rw [pow_one] at step
    rw [ffwFactor, if_pos hit, Nat.cast_add, Nat.cast_ofNat]
    exact step
  rw [ffwFactor, if_neg hit, Nat.cast_ofNat, div_self (by norm_num : (1000000:ℚ) ≠ 0)]
  exact one_le_pow₀ (ffw_rate m s)

theorem ffw_single (key : q ∈ eybKeys m) (short : k ∈ eybKs)
    (pr : r.Prime) (eq : r+1 = q*k) :
    eybRet m q ≤ ffwDebit m r * eybY m r := by
  have test := ffw_test m key short pr eq
  unfold ffwTest at test
  have cast :
      (ffwNum m k : ℚ) * (1000000 + eybScale m r) + 1000000^5 * ((q:ℚ)*k*1000000) ≤
      (ffwNum m k : ℚ) * ((q:ℚ)*k*1000000) + 1000000^5 * ((k:ℚ)*eybScale m q) := by
    exact_mod_cast test
  have edge : (r:ℚ)+1 = q*(k:ℚ) := by exact_mod_cast eq
  have aux : ((q:ℚ)-eybC m q)*k ≤ ffwBase m k * ((r:ℚ)-eybC m r) := by
    unfold eybC ffwBase
    rw [show (r:ℚ) = q*(k:ℚ)-1 by linarith only [edge]]
    linarith only [cast]
  have qp : 0 < q := by
    by_contra! bad
    rw [show q = 0 by omega, zero_mul] at eq
    omega
  apply le_trans _ (mul_le_mul_of_nonneg_right (ffw_base_le m eq) (eyb_y_pos m pr.one_lt).le)
  unfold eybRet eybY
  rw [←mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), edge]
  linarith only [mul_le_mul_of_nonneg_right aux (by positivity : (0:ℚ) ≤ q)]

/-- All single and multiple ordinary child tests are discharged. -/
theorem ffw_binary {n : ℕ} {S W : Finset ℕ}
    (D : Data n S) (shape : S = crlLabels 53) (C : chrClosed n S W) :
    (∏ q ∈ arn_terminals W, eybY m q) ≤
      (∏ r ∈ W \ arn_terminals W, ffwDebit m r) * arnRatio W :=
  eyb_complete m D shape C (fun r _ => ffw_debit m r)
    (fun _ key _ short _ rm edge => ffw_single m key short (ced_spec D (C.1 rm)).1 edge)

#print axioms ffw_rate
#print axioms ffw_debit
#print axioms ffw_base_le
#print axioms ffw_single
#print axioms ffw_binary

end FiveSeedForest
