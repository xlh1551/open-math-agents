import Anemone53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

/-- The four bases whose exponent has at least twelve factors of two. -/
def angBases : Finset ℕ := {11,19,53,79}

theorem ang_bases : ∀ s ∈ angBases, s ∈ crlLabels 53 ∧ 8 ≤ s ∧ s%2 = 1 ∧
    12 ≤ yrrLevel s ∧ 3542 ≤ acnWeight s := by
  decide +kernel

#print axioms ang_bases

/-- Repeated squaring keeps the dyadic power reduced at every step. -/
noncomputable def angResidue (s m : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) (s%m) (fun _ x => x^2%m)

theorem ang_residue (s m t : ℕ) : angResidue s m t = s^(2^t)%m := by
  induction t with
  | zero => simp [angResidue]
  | succ t ih =>
    change (angResidue s m t)^2%m = s^(2^(t+1))%m
    rw [ih, pow_succ (2:ℕ) t, pow_mul, Nat.pow_mod (s^(2^t)) 2 m]

#print axioms ang_residue

theorem ang_table : ∀ s ∈ angBases, ∀ t ∈ Ico 12 28,
    (angResidue s 8 t + 3)%8 ≠ 0 ∧
    ∀ p ∈ crlLabels 53, (angResidue s (p^2) t + 3)%(p^2) ≠ 0 := by
  decide +kernel

#print axioms ang_table

variable {s m t q : ℕ}

theorem ang_nonzero (test : (angResidue s m t + 3)%m ≠ 0) :
    ¬m ∣ s^(2^t)+3 := by
  intro dv
  have hz := Nat.mod_eq_zero_of_dvd dv
  rw [Nat.add_mod] at hz
  apply test
  rw [ang_residue, Nat.add_mod, Nat.mod_mod]
  exact hz

#print axioms ang_nonzero

/-- If the odd part is the selected root q alone, the shift q+1
has no square factor from the six labels 2, 11, 17, 19, 53 and 79. -/
theorem ang_labels (sm : s ∈ angBases) (lo : 12 ≤ t) (hi : t < 28)
    (eq : s^(2^t)+1 = 2*q) :
    ∀ p ∈ insert 2 (crlLabels 53), ¬p^2 ∣ q+1 := by
  obtain ⟨two, rest⟩ := ang_table s sm t (mem_Ico.mpr ⟨lo,hi⟩)
  have shift : s^(2^t)+3 = 2*(q+1) := by omega
  intro p pm sq
  rcases mem_insert.mp pm with rfl|m
  · apply ang_nonzero two
    rw [shift]
    exact Nat.mul_dvd_mul_left 2 sq
  apply ang_nonzero (rest p m)
  rw [shift]
  exact dvd_mul_of_dvd_right sq 2

#print axioms ang_labels

/-- Even the smallest permitted dyadic power forces a shift above
the product of sixty-one factors bounded by 2^107. -/
theorem ang_width (sm : s ∈ angBases) (lo : 12 ≤ t)
    (eq : s^(2^t)+1 = 2*q) :
    (2^107)^61 < q+1 := by
  have width : 2*(2^107)^61 ≤ (8:ℕ)^(2^12) := by decide +kernel
  have base := (ang_bases s sm).2.1
  have bound := width.trans ((Nat.pow_le_pow_right (by decide : 0 < 8)
    (Nat.pow_le_pow_right Nat.zero_lt_two lo)).trans (Nat.pow_le_pow_left base _))
  omega

#print axioms ang_width

end FiveSeedForest
