import Yew53Factor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n q i : ℕ} {S : Finset ℕ}

/-- A proper divisor certifies compositeness. Otherwise follow a
divisor of the shift until its size or residue is impossible. -/
def ywxPath : ℕ → List ℕ → Bool
  | _, [] => false
  | q, d :: L =>
    decide (2 ≤ d ∧ d < q ∧ d ∣ q) ||
      (decide (2 ≤ d ∧ d < 3000*3000 ∧ Nat.Coprime d ywxA ∧ d ∣ q+1) &&
        (decide (d < 3000 ∨ d%6 ≠ 1) || ywxPath d L))

theorem ywx_path (D : Data n S) (small : ywxSmall n S)
    (qm : q ∈ crdOutside n S \ S) (L : List ℕ)
    (ok : ywxPath q L = true) : False := by
  induction L generalizing q with
  | nil => simp [ywxPath] at ok
  | cons d L ih =>
    rw [ywxPath, Bool.or_eq_true, decide_eq_true_eq] at ok
    rcases ok with ⟨two, lt, dv⟩ | step
    · obtain ⟨m, out⟩ := mem_sdiff.mp qm
      exact Nat.not_prime_of_dvd_of_lt dv two lt (crl_plain D m out).2.1
    rw [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, decide_eq_true_eq] at step
    obtain ⟨⟨two, top, cop, dv⟩, rest⟩ := step
    obtain ⟨dm, big, res⟩ := ywx_jump D small qm two top cop dv
    exact ih (q := d) dm (rest.resolve_left (by omega))

def ywxAccept (q : ℕ) : Prop :=
  q = 623617 ∨ q = 10383361 ∨ ∃ L, ywxPath q L = true

def ywxRun : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | i, L :: R =>
    (decide (3072*i+1 = 623617 ∨ 3072*i+1 = 10383361) ||
      ywxPath (3072*i+1) L) && ywxRun (i+1) R

theorem ywx_run (R : List (List ℕ)) (ok : ywxRun i R = true)
    (j : ℕ) (low : i ≤ j) (high : j < i+R.length) : ywxAccept (3072*j+1) := by
  induction R generalizing i with
  | nil => simp at high; omega
  | cons L R ih =>
    rw [ywxRun, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
    by_cases eq : j = i
    · subst j
      rcases ok.1 with (a | b) | c
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      exact Or.inr (Or.inr ⟨L, c⟩)
    rw [List.length_cons] at high
    exact ih (i := i+1) ok.2 (by omega) (by omega)

#print axioms ywx_path
#print axioms ywx_run

end FiveSeedForest
