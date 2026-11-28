import TensorPrimeLift

/-! Simultaneous arithmetic on packed rows of the three-element field.
The two natural numbers encode the positive and negative indicators.
An overlapping pair of indicators contributes zero. -/
namespace TensorTernary
open Function Matrix
open scoped BigOperators

abbrev Word := ℕ × ℕ

def digit (w : Word) (j : ℕ) : ZMod 3 :=
  (if w.1.testBit j then 1 else 0) - (if w.2.testBit j then 1 else 0)

def diff (a b : ℕ) : ℕ := a ^^^ (a &&& b)

def add (a b : Word) : Word :=
  let ap := diff a.1 a.2
  let am := diff a.2 a.1
  let bp := diff b.1 b.2
  let bm := diff b.2 b.1
  let av := a.1 ^^^ a.2
  let bv := b.1 ^^^ b.2
  (diff ap bv ||| diff bp av ||| (am &&& bm),
   diff am bv ||| diff bm av ||| (ap &&& bp))

theorem digit_add (a b : Word) (j : ℕ) : digit (add a b) j = digit a j + digit b j := by
  simp only [add, digit, diff, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and]
  cases a.1.testBit j <;> cases a.2.testBit j <;>
    cases b.1.testBit j <;> cases b.2.testBit j <;> decide

def neg (a : Word) : Word := (a.2,a.1)

theorem digit_neg (a : Word) (j : ℕ) : digit (neg a) j = -digit a j := by
  exact (neg_sub _ _).symm

def scale (c : ℕ) (a : Word) : Word :=
  if c%3=1 then a else if c%3=2 then neg a else (0,0)

theorem digit_scale (c : ℕ) (a : Word) (j : ℕ) :
    digit (scale c a) j = (c : ZMod 3) * digit a j := by
  have h : ((c%3 : ℕ) : ZMod 3) = (c : ZMod 3) := ZMod.natCast_mod c 3
  rw [← h]
  have casesMod : c%3 = 0 ∨ c%3 = 1 ∨ c%3 = 2 := by omega
  rcases casesMod with h | h | h
  · simp [scale, h, digit]
  · simp [scale, h]
  · simp [scale, h, digit_neg]
    rw [show (2 : ZMod 3) = -1 by decide]
    simp

def total : (n : ℕ) → (Fin n → Word) → Word
  | 0, _ => (0,0)
  | n+1, f => add (total n (fun i => f i.castSucc)) (f (Fin.last n))

theorem digit_total (n j : ℕ) (f : Fin n → Word) :
    digit (total n f) j = ∑ i, digit (f i) j := by
  induction n with
  | zero => simp [total, digit]
  | succ n ih => rw [total, digit_add, Fin.sum_univ_castSucc, ih]

theorem unit_digit (i j : ℕ) : digit (2 ^ i, 0) j = if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j; simp [digit]
  · simp [digit, Nat.testBit_two_pow_of_ne, h]

#print axioms digit_add
#print axioms digit_scale
#print axioms digit_total
end TensorTernary
