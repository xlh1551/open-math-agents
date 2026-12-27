import GazaniaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- Unreduced nonnegative fractions. The representation includes
positivity of the denominator so all comparisons can use cross products. -/
def gerRep (n d : ℕ) (x : ℚ) : Prop := 0 < d ∧ (n:ℚ)/d = x

variable {a b c d : ℕ} {x y : ℚ}

theorem ger_mul (hx : gerRep a b x) (hy : gerRep c d y) :
    gerRep (a*c) (b*d) (x*y) := by
  refine ⟨Nat.mul_pos hx.1 hy.1, ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, ←div_mul_div_comm, hx.2, hy.2]

theorem ger_pow (hx : gerRep a b x) (v : ℕ) :
    gerRep (a^v) (b^v) (x^v) := by
  refine ⟨pow_pos hx.1 _, ?_⟩
  rw [Nat.cast_pow, Nat.cast_pow, ←div_pow, hx.2]

theorem ger_blt (h : a ≤ b) : b.blt a = false := by
  cases e : b.blt a with
  | false => rfl
  | true =>
    rw [Nat.blt_eq] at e
    exact False.elim (h.not_gt e)

theorem ger_one (hx : gerRep a b x) (h : x ≤ 1) : b.blt a = false := by
  have pos : 0 < (b:ℚ) := by exact_mod_cast hx.1
  apply ger_blt
  exact_mod_cast (div_le_one pos).mp (hx.2.le.trans h)

theorem ger_cmp (hx : gerRep a b x) (hy : gerRep c d y) (h : x ≤ y) :
    (b*c).blt (a*d) = false := by
  have bp : 0 < (b:ℚ) := by exact_mod_cast hx.1
  have dp : 0 < (d:ℚ) := by exact_mod_cast hy.1
  apply ger_blt
  have aux := (div_le_div_iff₀ bp dp).mp (hx.2.le.trans (h.trans hy.2.ge))
  rw [mul_comm b c]
  exact_mod_cast aux

theorem ger_rate53 : gerRep 1000045 1000000 gzn53 := by
  norm_num [gerRep, gzn53]

theorem ger_rate79 : gerRep 1000040 1000000 gzn79 := by
  norm_num [gerRep, gzn79]

/-- Four fraction pairs passed to the Boolean search. -/
structure GerInputs (o od b0 d0 b1 d1 b2 d2 : ℕ) (u : ℚ) (v : EybMode → ℚ) : Prop where
  outside : gerRep o od u
  primary : gerRep b0 d0 (v .primary)
  secondary : gerRep b1 d1 (v .secondary)
  tertiary : gerRep b2 d2 (v .tertiary)

#print axioms ger_mul
#print axioms ger_pow
#print axioms ger_blt
#print axioms ger_one
#print axioms ger_cmp
#print axioms ger_rate53
#print axioms ger_rate79

end FiveSeedForest
