import Teucrium53Keys

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

/-- An ordinary vertex in the original binary forest supplies a repeated
label congruent to two modulo three, and is outside the Lotus key set. -/
theorem teu_supplier (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    ∃ r ∈ sourceForest n S 2, r ∉ lotKeys ∧ ∃ z ∈ S, z % 3 = 2 ∧ z ∣ r+1 := by
  obtain ⟨t, Q, _, _, big, res, _, eq, _, _, _, _, factors,
    r, _, pr, dv, _, _, _, rem, z, sm, zr, hit⟩ := arn_complete D large
  obtain ⟨inside, ord, small⟩ := factors r pr dv
  have power : r ∣ 2^t+1 := by rw [eq]; exact dvd_mul_of_dvd_right dv _
  have rm : r ∈ sourceForest n S 2 := by
    unfold sourceForest
    rw [canopy_seed]
    exact inside
  exact ⟨r, rm, teu_absent pr big res small ord rem power, z, sm, zr, hit⟩

/-- A subset of the selected terminals must leave at least one
occurrence of a supplier label unpaid. This conclusion is independent
of the odd cost and of the choice of support. -/
theorem teu_spare {X : Finset ℕ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (sub : X ⊆ lotChosen n S) :
    ∃ z ∈ S, z % 3 = 2 ∧ ¬z^charge (sourceForest n S 2) z ∣ shiftProduct X := by
  let T := sourceForest n S 2
  obtain ⟨r, rm, away, z, sm, zr, hit⟩ := teu_supplier D large
  have inside : X ⊆ T := fun _ m => mem_of_mem_erase (lot_inside n S (sub m))
  have miss : r ∉ X := fun m => away (mem_inter.mp (sub m)).2
  have extra : z ∣ shiftProduct (T \ X) :=
    hit.trans (dvd_prod_of_mem (fun q : ℕ => q+1)
      (show r ∈ T \ X from mem_sdiff.mpr ⟨rm, miss⟩))
  have split : shiftProduct (T \ X) * shiftProduct X = shiftProduct T :=
    prod_sdiff (f := fun q : ℕ => q+1) inside
  refine ⟨z, sm, zr, ?_⟩
  intro full
  have bad : z^(charge T z + 1) ∣ shiftProduct T := by
    rw [pow_succ']
    exact (mul_dvd_mul extra full).trans (dvd_of_eq split)
  have pos : 0 < shiftProduct T := prod_pos (fun _ _ => Nat.succ_pos _)
  have pr := ((D.repeated z).mp sm).1
  have impossible : charge T z + 1 ≤ charge T z :=
    (pr.pow_dvd_iff_le_factorization pos.ne').mp bad
  exact (Nat.not_succ_le_self _) impossible

#print axioms teu_supplier
#print axioms teu_spare

end FiveSeedForest
