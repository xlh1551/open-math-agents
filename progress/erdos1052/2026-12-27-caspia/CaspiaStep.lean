import CaspiaChecks

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {t n q m r A B d : ℕ} {S : Finset ℕ} {xs : List ℕ} {next : CspNext}

theorem csp_gap (ab : A < B) (slots : 10 ≤ d)
    (ok : cspStep t xs r A B d next = true) :
    0 < (B-A)*(2^50+1)-19*B := by
  by_contra! h
  have eq : (B-A)*(2^50+1)-19*B = 0 := by omega
  rw [cspStep, if_neg (by omega)] at ok
  simp only [eq, if_true, Bool.false_eq_true] at ok

theorem csp_lower (ab : A < B) (low : r < q) (left : A*(q+1) ≤ B*q) :
    max (r+1) ((B-1)/(B-A)) < q+1 := by
  apply max_lt (by omega)
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < B-A)).mpr
  rw [mul_comm, Nat.sub_mul, Nat.mul_succ B]
  omega

-- An admissible shift leads to one of the checked children.
theorem csp_step (ht : t = 41 ∨ t = 53) (shape : S = crlLabels t)
    (spec : ∀ p ∈ xs.toFinset, p.Prime ∧ p ≠ 2)
    (qp : q.Prime) (out : q ∉ S) (res : q%6 = 1)
    (small : q < 2^50) (low : r < q)
    (ab : A < B) (slots : 10 ≤ d) (left : A*(q+1) ≤ B*q)
    (right : ((B-A)*(2^50+1)-19*B)*(q+1) ≤ (d-10)*B*(2^50+1))
    (div : q+1 ∣ 2^m*((∏ s ∈ S, crdPower n s)*∏ p ∈ xs.toFinset \ S, p))
    (budget : ∀ i : ℕ, 2^i ∣ q+1 → i+10 ≤ d)
    (ok : cspStep t xs r A B d next = true) :
    ∃ i : ℕ, 2^i ∣ q+1 ∧ next (q::xs) q (A*(q+1)) (B*q) (d-i) = true := by
  let Q : ℕ := 2^50+1
  let g := (B-A)*Q-19*B
  let L := max (r+1) ((B-1)/(B-A))
  let H := min (2^50) ((d-10)*B*Q/g)
  have gap : 0 < g := csp_gap ab slots ok
  have lo : L < q+1 := csp_lower ab low left
  have hi : q+1 ≤ H := by
    apply le_min small
    rw [Nat.le_div_iff_mul_le gap, mul_comm]
    exact right
  obtain ⟨i, ip, pay, mem⟩ :=
    csp_options ht shape spec qp out res lo hi (min_le_left _ _) div
  have bd := budget i pay
  have room : ¬ H ≤ L := (lo.trans_le hi).not_ge
  rw [cspStep, if_neg (by omega)] at ok
  dsimp only at ok
  rw [if_neg gap.ne', if_neg room] at ok
  have row := List.all_eq_true.mp ok (i-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel ip] at row
  have hit := List.all_eq_true.mp row (q+1) mem
  refine ⟨i, pay, ?_⟩
  simpa only [Nat.add_sub_cancel] using hit

#print axioms csp_gap
#print axioms csp_lower
#print axioms csp_step

end FiveSeedForest
