import Petunia53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {f k p H : ℕ}

/-- Work six binary digits at a time in the same base-two filter. -/
def phxPow (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, k => ((phxPow p f (k/64))^64 * 2^(k%64))%p

theorem phx_pow (p : ℕ) (room : k < 64^f) : phxPow p f k ≡ 2^k [MOD p] := by
  induction f generalizing k with
  | zero =>
    rw [pow_zero] at room
    rw [show k = 0 by omega, phxPow, pow_zero]
  | succ f ih =>
    rw [pow_succ] at room
    have half := ih (k := k/64) (by omega)
    rw [phxPow]
    apply (Nat.mod_modEq _ _).trans
    have step := (half.pow 64).mul_right (2^(k%64))
    rw [←pow_mul, ←pow_add, show k/64*64+k%64 = k by omega] at step
    exact step

def phxFermat (p : ℕ) : Bool := phxPow p (Nat.log2 p/6+1) (p-1) % p == 1

/-- Equality on every input, including composite numbers. -/
theorem phx_fermat (p : ℕ) : phxFermat p = pnxFermat p := by
  have small : p-1 < 2^(Nat.log2 p+1) := by
    by_cases zero : p = 0
    · subst p
      exact Nat.two_pow_pos _
    exact (Nat.sub_le p 1).trans_lt
      (lt_of_not_ge fun le => (Nat.not_succ_le_self _) ((Nat.le_log2 zero).mpr le))
  have wide : p-1 < 64^(Nat.log2 p/6+1) := by
    rw [show (64:ℕ) = 2^6 by decide, ←pow_mul]
    exact small.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have same := (phx_pow p wide).trans (pnx_pow p small).symm
  change phxPow p (Nat.log2 p/6+1) (p-1) % p = pnxPow p (Nat.log2 p+1) (p-1) % p at same
  rw [phxFermat, pnxFermat, same]

/-- Test the usual three short certificates and the most common
interval first. All other choices remain available as a fallback. -/
def phxOrr (visit : OrrVisit) (L j u v : ℕ) : Bool :=
  olvTier L j u v 12 377 || (olvTier L j u v 13 186 ||
    (olvTier L j u v 11 759 || (orrTrial visit L j u v 12 377 || orrRun visit L j u v)))

theorem phx_orr (visit : OrrVisit) (L j u v : ℕ) :
    phxOrr visit L j u v = orrRun visit L j u v := by
  have tier {a b : ℕ} (hit : (a,b) ∈ olvLevels) :
      (olvTier L j u v a b || orrRun visit L j u v) = orrRun visit L j u v := by
    rw [Bool.eq_iff_iff, Bool.or_eq_true]
    refine ⟨fun h => ?_, Or.inr⟩
    rcases h with found|done
    · rw [orrRun, Bool.or_eq_true, olvStop]
      exact Or.inl (List.any_eq_true.mpr ⟨(a,b), hit, found⟩)
    exact done
  have trial : (orrTrial visit L j u v 12 377 || orrRun visit L j u v) =
      orrRun visit L j u v := by
    rw [Bool.eq_iff_iff, Bool.or_eq_true]
    refine ⟨fun h => ?_, Or.inr⟩
    rcases h with found|done
    · rw [orrRun, Bool.or_eq_true]
      exact Or.inr (List.any_eq_true.mpr ⟨(12,377), by decide, found⟩)
    exact done
  rw [phxOrr, trial, tier (a:=11) (b:=759) (by decide),
    tier (a:=13) (b:=186) (by decide), tier (a:=12) (b:=377) (by decide)]

#print axioms phx_pow
#print axioms phx_fermat
#print axioms phx_orr

end FiveSeedForest
