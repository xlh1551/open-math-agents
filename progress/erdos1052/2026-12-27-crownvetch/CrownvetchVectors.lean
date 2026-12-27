import CrownvetchCrocosmia

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

def crwH (t : ℕ) (v : ChvVector) (s : ℕ) : ℕ :=
  if s = 11 then v.1 else if s = 17 then v.2.1 else if s = 19 then v.2.2.1
  else if s = t then v.2.2.2.1 else v.2.2.2.2

/-- Test the inexpensive ratio and full price inequalities once per vector
before testing any of the eight subsets of the flag set. -/
abbrev crwValid (t : ℕ) (a b : Bool) (v : ChvVector) : Prop :=
  let S := crlLabels t
  let h := crwH t v
  let M := chvProduct t v
  let m := Nat.log2 M + 1
  2 * 2^m < 3 * M ∧
    cwlFixed S a b * ctoFloor b * crcWeight S a 0 h ≤ cwlBound m a ∧
    ∃ E ∈ cwlFlags.powerset, crcTests S a b m M h E

theorem crw_equal {t : ℕ} (ht : t = 41 ∨ t = 53) (T : Finset ℕ) :
    ∀ s ∈ crlLabels t, crwH t (chvVector T t) s = charge T s := by
  rcases ht with rfl|rfl <;> simp [crlLabels, crwH, chvVector]

theorem crw_congr {S E : Finset ℕ} {a b : Bool} {m M : ℕ} {h h' : ℕ → ℕ}
    (eq : ∀ s ∈ S, h s = h' s) (test : crcTests S a b m M h E) :
    crcTests S a b m M h' E := by
  have same (i : ℕ) : crcWeight S a i h = crcWeight S a i h' := by
    unfold crcWeight
    exact prod_congr rfl fun s sm => by rw [eq s sm]
  have rest (i : ℕ) :
      crcWeight S a i (fun s => h s - crcDebit E s) =
      crcWeight S a i (fun s => h' s - crcDebit E s) := by
    unfold crcWeight
    exact prod_congr rfl fun s sm => by simp only [eq s sm]
  dsimp only [crcTests] at test ⊢
  rw [same, rest, rest] at test
  refine ⟨test.1, test.2.imp_right fun e => ⟨?_, e.2⟩⟩
  intro s sm
  rw [←eq s sm]
  exact e.1 s sm

#print axioms crw_equal
#print axioms crw_congr

end FiveSeedForest
