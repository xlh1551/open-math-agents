import Ixia41Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- Unreduced nonnegative fractions. The representation includes
positivity of the denominator so all comparisons can use cross products. -/
def jbrRep (n d : ℕ) (x : ℚ) : Prop := 0 < d ∧ (n:ℚ)/d = x

variable {a b c d : ℕ} {x y : ℚ}

theorem jbr_mul (hx : jbrRep a b x) (hy : jbrRep c d y) :
    jbrRep (a*c) (b*d) (x*y) := by
  refine ⟨Nat.mul_pos hx.1 hy.1, ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, ←div_mul_div_comm, hx.2, hy.2]

theorem jbr_pow (hx : jbrRep a b x) (v : ℕ) :
    jbrRep (a^v) (b^v) (x^v) := by
  refine ⟨pow_pos hx.1 _, ?_⟩
  rw [Nat.cast_pow, Nat.cast_pow, ←div_pow, hx.2]

theorem jbr_blt (h : a ≤ b) : b.blt a = false := by
  cases e : b.blt a with
  | false => rfl
  | true =>
    rw [Nat.blt_eq] at e
    exact False.elim (h.not_gt e)

theorem jbr_one (hx : jbrRep a b x) (h : x ≤ 1) : b.blt a = false := by
  have pos : 0 < (b:ℚ) := by exact_mod_cast hx.1
  apply jbr_blt
  exact_mod_cast (div_le_one pos).mp (hx.2.le.trans h)

theorem jbr_cmp (hx : jbrRep a b x) (hy : jbrRep c d y) (h : x ≤ y) :
    (b*c).blt (a*d) = false := by
  have bp : 0 < (b:ℚ) := by exact_mod_cast hx.1
  have dp : 0 < (d:ℚ) := by exact_mod_cast hy.1
  apply jbr_blt
  have aux := (div_le_div_iff₀ bp dp).mp (hx.2.le.trans (h.trans hy.2.ge))
  rw [mul_comm b c]
  exact_mod_cast aux

theorem jbr_rate41 : jbrRep 1000045 1000000 ixb41 := by
  norm_num [jbrRep, ixb41]

theorem jbr_rate79 : jbrRep 1000040 1000000 ixb79 := by
  norm_num [jbrRep, ixb79]

/-- The outside and binary inputs passed to the Boolean search. -/
structure JbrInputs (o od b0 d0 : ℕ) (u v : ℚ) : Prop where
  outside : jbrRep o od u
  primary : jbrRep b0 d0 v

#print axioms jbr_mul
#print axioms jbr_pow
#print axioms jbr_blt
#print axioms jbr_one
#print axioms jbr_cmp
#print axioms jbr_rate41
#print axioms jbr_rate79

end FiveSeedForest
