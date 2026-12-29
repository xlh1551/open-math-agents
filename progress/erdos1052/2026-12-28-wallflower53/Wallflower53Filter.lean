import Viscaria53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {f k p : ℕ}

/-- Six-bit modular powering as in Phlox53Power, now with base five. -/
def wlfPow (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, k => ((wlfPow p f (k/64))^64 * 5^(k%64))%p

theorem wlf_pow (p : ℕ) (room : k < 64^f) : wlfPow p f k ≡ 5^k [MOD p] := by
  induction f generalizing k with
  | zero =>
    rw [pow_zero] at room
    rw [show k = 0 by omega, wlfPow, pow_zero]
  | succ f ih =>
    rw [pow_succ] at room
    have half := ih (k := k/64) (by omega)
    rw [wlfPow]
    apply (Nat.mod_modEq _ _).trans
    have step := (half.pow 64).mul_right (5^(k%64))
    rw [←pow_mul, ←pow_add, show k/64*64+k%64 = k by omega] at step
    exact step

def wlfFermat (p : ℕ) : Bool := wlfPow p (Nat.log2 p/6+1) (p-1) % p == 1

theorem wlf_fermat (pr : p.Prime) (ne : p ≠ 5) : wlfFermat p = true := by
  have small : p-1 < 2^(Nat.log2 p+1) :=
    (Nat.sub_le p 1).trans_lt
      (lt_of_not_ge fun le => (Nat.not_succ_le_self _) ((Nat.le_log2 pr.ne_zero).mpr le))
  have wide : p-1 < 64^(Nat.log2 p/6+1) := by
    rw [show (64:ℕ) = 2^6 by decide, ←pow_mul]
    exact small.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have cop : Nat.Coprime 5 p := (Nat.coprime_primes Nat.prime_five pr).mpr ne.symm
  have congr := (wlf_pow p wide).trans (Nat.ModEq.pow_card_sub_one_eq_one pr cop)
  change wlfPow p (Nat.log2 p/6+1) (p-1) % p = 1%p at congr
  rw [Nat.mod_eq_of_lt pr.one_lt] at congr
  exact beq_iff_eq.mpr congr

def wlfFilter (p : ℕ) : Bool :=
  p%6 == 1 && decide (p ∉ tlxU) && wlfFermat p

theorem wlf_filter (pr : p.Prime) (rem : p%6 = 1) (miss : p ∉ tulKeys false) :
    wlfFilter p = true := by
  have out : p ∉ tlxU := fun h => miss (List.mem_toFinset.mpr h)
  rw [wlfFilter, rem, decide_eq_true out, wlf_fermat pr (by omega)]
  rfl

#print axioms wlf_pow
#print axioms wlf_fermat
#print axioms wlf_filter

end FiveSeedForest
