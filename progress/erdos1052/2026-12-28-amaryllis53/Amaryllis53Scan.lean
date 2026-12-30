import Amaryllis53Factor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 12000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

/-- For a fixed child r, scan the remaining multipliers of the
shift. Starting a new chain uses r = 1. -/
def amlScan (C : ℕ) (go : ℕ → Bool) (r : ℕ) : Bool :=
  oxsAll (fun _ u => go (u*r-1)) (58000/r) (C/r) (Nat.log2 (C/r)) adoSupport

/-- Rejected candidates impose no conditions. Every prime that passes
the filters must satisfy the requested test, and every possible parent
of that prime must be checked. -/
def amlNode (C : ℕ) (test go : ℕ → Bool) (p : ℕ) : Bool :=
  (p%6 != 1) || (Nat.gcd p ajuDivisors.prod != 1) || !(phxFermat p) ||
    (test p && (C.blt (2*p) || go p))

/-- An exhausted depth budget fails unconditionally. -/
def amlWalk (C : ℕ) (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, r => amlScan C (amlNode C test (amlWalk C test f)) r

/-- One piece can select any set of initial primes. Subsequent steps
are unrestricted. -/
def amlPart (C : ℕ) (test gate : ℕ → Bool) (f : ℕ) : Bool :=
  amlScan C (fun p => !(gate p) || amlNode C test (amlWalk C test f) p) 1

variable {p r i w C f : ℕ} {go test gate : ℕ → Bool}

theorem aml_scan (rp : 0 < r) (pos : 1 ≤ i) (eq : p+1 = 2^i*w*r)
    (cover : oxsCover w adoSupport) (low : 58000 ≤ p) (high : p+1 ≤ C)
    (ok : amlScan C go r = true) : go p = true := by
  have lo : 58000/r < 2^i*w :=
    (Nat.div_lt_iff_lt_mul rp).mpr (by rw [← eq]; omega)
  have hi : 2^i*w ≤ C/r :=
    (Nat.le_div_iff_mul_le rp).mpr (by rwa [← eq])
  have positive : 0 < 2^i*w := (Nat.zero_le _).trans_lt lo
  have wp : 0 < w := Nat.pos_of_ne_zero fun zero => by
    rw [zero, mul_zero] at positive
    exact (Nat.lt_irrefl 0) positive
  have budget : i ≤ Nat.log2 (C/r) :=
    (Nat.le_log2 (positive.trans_le hi).ne').mpr ((Nat.le_mul_of_pos_right _ wp).trans hi)
  unfold amlScan at ok
  have hit := oxs_all ado_sorted cover pos budget lo hi ok
  change go (2^i*w*r-1) = true at hit
  rwa [← eq, Nat.add_sub_cancel] at hit

theorem aml_node (prime : p.Prime) (res : p%6 = 1) (low : 58000 ≤ p)
    (ok : amlNode C test go p = true) :
    test p = true ∧ (2*p ≤ C → go p = true) := by
  have pass : phxFermat p = true := (phx_fermat p).trans (pnx_pass p (by omega) prime)
  simp only [amlNode, res, ali_sieve prime (by omega), pass, bne_self_eq_false,
    Bool.not_true, Bool.false_or, Bool.and_eq_true] at ok
  exact ⟨ok.1, fun room => by simpa only [ger_blt room, Bool.false_or] using ok.2⟩

theorem aml_walk (rp : 0 < r) (pos : 1 ≤ i) (eq : p+1 = 2^i*w*r)
    (cover : oxsCover w adoSupport) (low : 58000 ≤ p) (high : p+1 ≤ C)
    (ok : amlWalk C test f r = true) :
    ∃ g, amlNode C test (amlWalk C test g) p = true := by
  cases f with
  | zero => simp [amlWalk] at ok
  | succ g =>
    rw [amlWalk] at ok
    exact ⟨g,aml_scan rp pos eq cover low high ok⟩

theorem aml_start (pos : 1 ≤ i) (eq : p+1 = 2^i*w*1)
    (cover : oxsCover w adoSupport) (low : 58000 ≤ p) (high : p+1 ≤ C)
    (active : gate p = true) (ok : amlPart C test gate f = true) :
    amlNode C test (amlWalk C test f) p = true := by
  unfold amlPart at ok
  have hit := aml_scan (by decide : 0 < 1) pos eq cover low high ok
  simpa only [active, Bool.not_true, Bool.false_or] using hit

#print axioms aml_scan
#print axioms aml_node
#print axioms aml_walk
#print axioms aml_start

end FiveSeedForest
