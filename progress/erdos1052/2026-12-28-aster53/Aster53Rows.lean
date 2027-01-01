import Aster53Bound

open Finset
open scoped Nat BigOperators Classical

namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 200000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

/-- Binary powering for the small modular computations in the table. -/
noncomputable def axpPow (x m : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m)
    (fun _ prev e => (prev (e / 2)^2 * x^(e % 2)) % m)

/-- The initial periods are the odd parts of p-1 on the five labels. -/
def axpStep (p i : ℕ) : ℕ :=
  if i = 0 then
    if p = 11 then 5 else if p = 17 then 1 else if p = 19 then 9
    else if p = 53 then 13 else 39
  else p

noncomputable def axpPeriod (p : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun i period => period * axpStep p i)

/-- Retain the reduced exponents below the height cap that vanish in the
current modulus. Each previous representative has at most p successors. -/
noncomputable def axpRows (x p : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) [0] fun i old =>
    let m := p^(i+1)
    let candidates := old.flatMap fun r =>
      (List.range (axpStep p i)).map fun digit => r + axpPeriod p i * digit
    candidates.filter fun r => decide
      (r < 2^18 ∧ (axpPow x m 18 r + x + 2) % m = 0)

theorem axp_pow (x m f e : ℕ) (cap : e < 2^f) :
    axpPow x m f e = x^e % m := by
  induction f generalizing e with
  | zero =>
    have eq : e = 0 := by
      simp only [pow_zero] at cap
      omega
    subst e
    simp [axpPow]
  | succ f ih =>
    have half : e / 2 < 2^f := by
      rw [pow_succ] at cap
      omega
    change ((axpPow x m f (e / 2))^2 * x^(e % 2)) % m = _
    rw [ih _ half]
    have hmod := (Nat.mod_modEq (x^(e / 2)) m).pow 2
    have hprod := hmod.mul_right (x^(e % 2))
    have he : e / 2 * 2 + e % 2 = e := by omega
    change (((x^(e / 2)) % m)^2 * x^(e % 2)) % m = ((x^(e / 2))^2 * x^(e % 2)) % m at hprod
    rw [← pow_mul, ← pow_add, he] at hprod
    exact hprod

#print axioms axp_pow

end FiveSeedForest
