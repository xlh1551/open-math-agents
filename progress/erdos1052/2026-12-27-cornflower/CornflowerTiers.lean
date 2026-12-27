import CorianderComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

-- An entry is a witness and its price. After the listed witnesses
-- the uniform price b applies to all remaining occurrences.
def cftFirst (b : ℚ) : List (ℕ × ℚ) → ℚ
  | [] => b
  | x :: _ => x.2

def cftGood (b : ℚ) : List (ℕ × ℚ) → Bool
  | [] => decide (0 < b ∧ b ≤ 1)
  | x :: d => decide (0 < x.2 ∧ x.2 ≤ cftFirst b d) && cftGood b d

def cftPrice (b : ℚ) : List (ℕ × ℚ) → ℕ → ℚ
  | [], _ => b
  | x :: d, q => if q = x.1 then x.2 else cftPrice b d q

def cftCost (b : ℚ) : List (ℕ × ℚ) → ℕ → ℚ
  | [], h => b ^ h
  | _ :: _, 0 => 1
  | x :: d, h+1 => x.2 * cftCost b d h

variable {b : ℚ} {d : List (ℕ × ℚ)} {x : ℕ × ℚ} {i j : ℕ}

theorem cft_cons (good : cftGood b (x :: d) = true) :
    (0 < x.2 ∧ x.2 ≤ cftFirst b d) ∧ cftGood b d = true := by
  rwa [cftGood, Bool.and_eq_true, decide_eq_true_eq] at good

theorem cft_bounds (good : cftGood b d = true) :
    0 < cftFirst b d ∧ cftFirst b d ≤ b ∧ b ≤ 1 := by
  induction d with
  | nil =>
    rw [cftGood, decide_eq_true_eq] at good
    exact ⟨good.1, le_rfl, good.2⟩
  | cons x d ih =>
    obtain ⟨⟨pos, le⟩, rest⟩ := cft_cons good
    exact ⟨pos, le.trans (ih rest).2.1, (ih rest).2.2⟩

theorem cft_le (good : cftGood b d = true) (q : ℕ) : cftPrice b d q ≤ b := by
  induction d with
  | nil => exact le_rfl
  | cons x d ih =>
    rw [cftPrice]
    split_ifs
    · exact (cft_bounds good).2.1
    exact ih (cft_cons good).2

theorem cft_zero (b : ℚ) (d : List (ℕ × ℚ)) : cftCost b d 0 = 1 := by
  cases d <;> simp [cftCost]

theorem cft_pos (good : cftGood b d = true) (i : ℕ) : 0 < cftCost b d i := by
  induction d generalizing i with
  | nil =>
    rw [cftGood, decide_eq_true_eq] at good
    exact pow_pos good.1 i
  | cons x d ih =>
    obtain ⟨⟨pos, _⟩, rest⟩ := cft_cons good
    cases i with
    | zero => exact zero_lt_one
    | succ i => exact mul_pos pos (ih (i := i) rest)

theorem cft_anti (good : cftGood b d = true) (le : i ≤ j) :
    cftCost b d j ≤ cftCost b d i := by
  induction d generalizing i j with
  | nil =>
    rw [cftGood, decide_eq_true_eq] at good
    exact pow_le_pow_of_le_one good.1.le good.2 le
  | cons x d ih =>
    obtain ⟨⟨pos, _⟩, rest⟩ := cft_cons good
    cases j with
    | zero =>
      rw [show i = 0 by omega]
    | succ j =>
      cases i with
      | zero =>
        have bound : cftCost b d j ≤ 1 := by
          rw [← cft_zero b d]
          exact ih rest (Nat.zero_le j)
        have lo : x.2 ≤ 1 := (cft_bounds good).2.1.trans (cft_bounds good).2.2
        exact (mul_le_of_le_one_right pos.le bound).trans lo
      | succ i =>
        exact mul_le_mul_of_nonneg_left (ih rest (Nat.le_of_succ_le_succ le)) pos.le

/-- The ratio of consecutive products is at least the first price. -/
theorem cft_next (good : cftGood b d = true) (i : ℕ) :
    cftFirst b d * cftCost b d i ≤ cftCost b d (i+1) := by
  induction d generalizing i with
  | nil => rw [cftFirst, cftCost, cftCost, pow_succ']
  | cons x d ih =>
    obtain ⟨⟨pos, le⟩, rest⟩ := cft_cons good
    cases i with
    | zero => rw [cftFirst, cft_zero, cftCost, cft_zero]
    | succ i =>
      have step := mul_le_mul_of_nonneg_right le (cft_pos rest i).le
      exact mul_le_mul_of_nonneg_left (step.trans (ih (i := i) rest)) pos.le

theorem cft_skip (good : cftGood b (x :: d) = true) (i : ℕ) :
    cftCost b (x :: d) i ≤ cftCost b d i := by
  obtain ⟨⟨_, le⟩, rest⟩ := cft_cons good
  cases i with
  | zero => rw [cft_zero, cft_zero]
  | succ i =>
    exact (mul_le_mul_of_nonneg_right le (cft_pos rest i).le).trans (cft_next rest i)

/-- A witness can be charged at most once. If it is absent, the first
L.card prices still give a lower bound for the product. -/
theorem cft_product {L : Finset ℕ} {A : ℕ → ℚ} (good : cftGood b d = true)
    (entry : ∀ q ∈ L, cftPrice b d q ≤ A q) :
    cftCost b d L.card ≤ ∏ q ∈ L, A q := by
  induction d generalizing L with
  | nil =>
    rw [cftGood, decide_eq_true_eq] at good
    rw [cftCost, ←prod_const]
    exact prod_le_prod (fun _ _ => good.1.le) entry
  | cons x d ih =>
    obtain ⟨⟨pos, _⟩, rest⟩ := cft_cons good
    have later (q : ℕ) (h : q ∈ L) (ne : q ≠ x.1) : cftPrice b d q ≤ A q := by
      simpa only [cftPrice, if_neg ne] using entry q h
    by_cases hit : x.1 ∈ L
    · have first : x.2 ≤ A x.1 := by
        have e := entry x.1 hit
        rw [cftPrice, if_pos rfl] at e
        exact e
      have bound := ih (L := L.erase x.1) rest
        (fun q h => later q (mem_of_mem_erase h) (mem_erase.mp h).1)
      rw [←card_erase_add_one hit, cftCost, ←mul_prod_erase L A hit]
      exact mul_le_mul first bound (cft_pos rest _).le (pos.le.trans first)
    exact (cft_skip good L.card).trans (ih rest
      (fun q h => later q h (fun e => hit (e ▸ h))))

#print axioms cft_cons
#print axioms cft_bounds
#print axioms cft_le
#print axioms cft_zero
#print axioms cft_pos
#print axioms cft_anti
#print axioms cft_next
#print axioms cft_skip
#print axioms cft_product

end FiveSeedForest
