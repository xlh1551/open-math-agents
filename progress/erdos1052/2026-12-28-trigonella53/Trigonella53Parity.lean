import Trigonella53Count

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

theorem tgn_prod {Z : Finset ℕ} {f : ℕ → ℕ} {c : ℕ}
    (same : ∀ p ∈ Z, Nat.ModEq 3 (f p) c) :
    Nat.ModEq 3 (∏ p ∈ Z, f p) (c^Z.card) := by
  induction Z using Finset.induction_on with
  | empty => rw [prod_empty, card_empty, pow_zero]
  | @insert p Z miss ih =>
    rw [prod_insert miss, card_insert_of_notMem miss, pow_succ']
    exact (same p (mem_insert_self _ _)).mul (ih fun q qm => same q (mem_insert_of_mem qm))

theorem tgn_residue (D : Data n S) (q : ℕ) (qm : q ∈ crdOutside n S) :
    Nat.ModEq 3 (crdPower n q) 1 := by
  by_cases sm : q ∈ S
  · have sq : ∀ s ∈ S, Nat.ModEq 3 (s^2) 1 := by
      rcases D.shape with h|h <;> rw [h] <;> decide +kernel
    obtain ⟨k, eq⟩ := cst_even D sm
    have same := (sq q sm).pow k
    rw [←pow_mul, ←eq, one_pow] at same
    exact same
  obtain ⟨eq, _, res⟩ := crl_plain D qm sm
  rw [eq]
  change q % 3 = 1 % 3
  omega

/-- Every outside prime power is one modulo three. Hence each shifted
power contributes minus one to the normalized balance. -/
theorem tgn_mod_three (D : Data n S) :
    Nat.ModEq 3 (aubOdd S (sourceForest n S 2) * 2^(crdOutside n S).card)
      (2^kdnM n S) := by
  let M := aubOdd S (sourceForest n S 2)
  let O := crdOutside n S
  have bal : M * (∏ p ∈ O, (crdPower n p + 1)) =
      2^kdnM n S * ∏ p ∈ O, crdPower n p := (crd_range D).2.2.2
  have left := (tgn_prod (Z := O) (f := fun p => crdPower n p + 1) (c := 2)
    (fun p pm => (tgn_residue D p pm).add_right 1)).mul_left M
  have right := (tgn_prod (Z := O) (f := crdPower n) (c := 1)
    (tgn_residue D)).mul_left (2^kdnM n S)
  rw [bal] at left
  rw [one_pow, mul_one] at right
  exact left.symm.trans right

theorem tgn_even {k : ℕ} (h : Nat.ModEq 3 (2^k) 1) : k % 2 = 0 := by
  by_contra odd
  have ex : 2*(k/2)+1 = k := by omega
  have test := (show Nat.ModEq 3 (2^2) 1 by decide).pow (k/2)
  rw [←pow_mul, one_pow] at test
  have two := test.mul_right 2
  rw [←pow_succ, ex, one_mul] at two
  exact (by decide : ¬ Nat.ModEq 3 2 1) (two.symm.trans h)

theorem tgn_parity (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (kdnOutside n S false).card % 2 = 1 := by
  have shape := (scl_equality D large cost).1
  have vec : chvVector (sourceForest n S 2) 53 = tmxH50.1 :=
    ((trx_complete D large cost).2 at60).2.1
  have m : Nat.ModEq 3 (aubOdd S (sourceForest n S 2)) 1 := by
    rw [←(mlw_index D shape).1, vec]
    decide +kernel
  have dyadic : Nat.ModEq 3 (2^kdnM n S) 1 := by rw [at60]; decide +kernel
  have eq := m.mul_right (2^(crdOutside n S).card)
  rw [one_mul] at eq
  have even := tgn_even (eq.symm.trans ((tgn_mod_three D).trans dyadic))
  have size : (crdOutside n S \ S).card + S.card = (crdOutside n S).card :=
    card_sdiff_add_card_eq_card (crd_cover D)
  have five : S.card = 5 := by rw [shape]; decide
  have full : kdnOutside n S false = crdOutside n S \ S := by simp [kdnOutside, clvDrop]
  rw [full]
  omega

#print axioms tgn_prod
#print axioms tgn_residue
#print axioms tgn_mod_three
#print axioms tgn_even
#print axioms tgn_parity

end FiveSeedForest
