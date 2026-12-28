import Torilis53Budget

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

def trxRate : ℚ := 1000018/1000000
def trxDebit (r p : ℕ) : ℚ := if p = r then trxRate else 1

variable {p q r k : ℕ}

theorem trx_keys : ∀ q ∈ llbKeys, ∀ p ∈ tlxT.toFinset, ¬q ∣ p+1 := by
  decide +kernel

theorem trx_mult : ∀ q ∈ llbKeys, ∀ k ∈ eybKs, 17 ∣ q*k → q*k % 8 = 4 →
    k = 68 ∨ k = 1292 := by
  decide +kernel

/-- Every failed price at multiplier 68 gives a composite parent
or the value excluded by the descended prime index. -/
theorem trx_68 : ∀ q ∈ llbKeys,
    llbRet q ≤ trxRate * llbY (q*68-1) ∨ q*68-1 = 82483 ∨
    ∃ d ∈ [5,7,13,37,107,191], 2 ≤ d ∧ d < q*68-1 ∧ d ∣ q*68-1 := by
  decide +kernel

theorem trx_1292 : ∀ q ∈ llbKeys,
    llbRet q ≤ trxRate * llbY (q*1292-1) := by
  decide +kernel

theorem trx_rate : 1 ≤ trxRate := by decide +kernel

theorem trx_debit (r p : ℕ) : 1 ≤ trxDebit r p := by
  unfold trxDebit
  split
  · exact trx_rate
  exact le_rfl

theorem trx_price (pr : r.Prime) (ne : r ≠ 82483) (rem : r % 8 = 3)
    (hit : 17 ∣ r+1) (key : q ∈ llbKeys) (short : k ∈ eybKs) (eq : r+1 = q*k) :
    llbRet q ≤ trxRate * llbY r := by
  have factors := trx_mult q key k short (eq ▸ hit) (by rw [←eq]; omega)
  rcases factors with rfl | rfl
  · have row := trx_68 q key
    rw [show q*68-1 = r by omega] at row
    rcases row with valid | same | ⟨d, _, two, lt, dv⟩
    · exact valid
    · exact (ne same).elim
    exact (Nat.not_prime_of_dvd_of_lt dv two lt pr).elim
  have row := trx_1292 q key
  rw [show q*1292-1 = r by omega] at row
  exact row

theorem trx_sum (r : ℕ) (V : Finset ℕ) : (∏ p ∈ V, trxDebit r p) ≤ trxRate := by
  by_cases mem : r ∈ V
  · have self : trxDebit r r = trxRate := if_pos rfl
    rw [←mul_prod_erase V (trxDebit r) mem, self]
    have rest : (∏ p ∈ V.erase r, trxDebit r p) = 1 :=
      prod_eq_one fun p pm => if_neg (mem_erase.mp pm).1
    rw [rest, mul_one]
  have rest : (∏ p ∈ V, trxDebit r p) = 1 :=
    prod_eq_one fun p pm => if_neg (show p ≠ r from fun eq => mem (eq ▸ pm))
  rw [rest]
  exact trx_rate

#print axioms trx_keys
#print axioms trx_mult
#print axioms trx_68
#print axioms trx_1292
#print axioms trx_rate
#print axioms trx_debit
#print axioms trx_price
#print axioms trx_sum

end FiveSeedForest
