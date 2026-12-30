import Alder53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

/-- A table value is coprime to the product of all unavailable entries. -/
def aliFree (J B : List ℕ) (z : ℕ) : Bool :=
  Nat.gcd z (B.filter fun q => !(J.contains q)).prod == 1

theorem ali_free {J B : List ℕ} {z : ℕ}
    (base : ∀ q ∈ B, q.Prime ∧ q ∉ crlLabels 53)
    (ok : aldAvailable J B z = true) : aliFree J B z = true := by
  have product (T : List ℕ) (each : ∀ q ∈ T, z.Coprime q) : z.Coprime T.prod := by
    induction T with
    | nil => simp
    | cons q T ih =>
      rw [List.prod_cons, Nat.coprime_mul_iff_right]
      exact ⟨each q (by simp), ih fun a am => each a (by simp [am])⟩
  unfold aliFree
  apply beq_iff_eq.mpr
  apply product
  intro q qm
  obtain ⟨inB, missing⟩ := List.mem_filter.mp qm
  have miss : q ∉ J := by simpa [List.contains_iff_mem] using missing
  unfold aldAvailable at ok
  have available := of_decide_eq_true (List.all_eq_true.mp ok q inB)
  exact ((base q inB).1.coprime_iff_not_dvd.mpr (available.resolve_left miss)).symm

#print axioms ali_free

end FiveSeedForest
