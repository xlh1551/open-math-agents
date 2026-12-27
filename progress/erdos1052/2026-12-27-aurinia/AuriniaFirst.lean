import AuriniaState

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p b j C : ℕ} {S T : Finset ℕ}

def aurStarts : Finset (ℕ × ℕ × ℕ) :=
  {(11,11,8),(11,17,9),(11,19,9),(11,41,10),(11,53,10),
   (11,79,11),(17,11,9),(17,17,9),(17,41,11),(17,53,11),
   (41,11,10),(41,17,11),(41,19,11),(41,41,12),(41,79,13),
   (53,11,10),(53,17,11),(53,19,11),(53,53,13),(53,79,13)}

theorem aur_card : aurStarts.card=20 := by decide +kernel

theorem aur_table :
    ∀ S∈({{11,17,19,41,79},{11,17,19,53,79}} : Finset (Finset ℕ)),
    ∀ z∈S,z%3=2 → ∀ w∈S,
    let d := Nat.log 2 (3*(z*w))
    200*(3*(z*w))*2^31≤363*2^d*(2^31+1) → (z,w,d)∈aurStarts := by
  decide +kernel

theorem aur_first (m : T∈ascCandidates S p) (cost : oddCost S T=2) :
    ∃ r z w d : ℕ,AurContext p S T r z w d ∧ AurState T r w d 1 {w} d ∧
      (z,w,d)∈aurStarts := by
  obtain ⟨r,z,w,d,C,st,lo,hi,cut⟩ := aur_initial m cost
  have shape : S∈({{11,17,19,41,79},{11,17,19,53,79}} : Finset (Finset ℕ)) := by
    simp only [mem_insert,mem_singleton]
    exact (asc_mem.mp m).2.1
  have eq := Nat.log_eq_of_pow_le_of_lt_pow lo.le hi
  refine ⟨r,z,w,d,C,st,?_⟩
  rw [←eq] at cut ⊢
  exact aur_table S shape z C.zm C.res w C.wm cut

#print axioms aur_card
#print axioms aur_table
#print axioms aur_first

end FiveSeedForest
