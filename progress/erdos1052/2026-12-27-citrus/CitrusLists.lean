import CistusComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n : ℕ} {S : Finset ℕ}

def citFortyOne : List ℕ := [
  37, 43, 67, 151, 157, 163, 241, 271, 373,
  577, 607, 631, 967, 1087, 1291, 2311, 2887, 3001,
  3343, 3361, 3607, 4597, 5167, 5323]

def citFiftyThree : List ℕ := [
  37, 43, 67, 151, 157, 211, 241, 271, 373,
  577, 607, 631, 967, 1087, 1291, 1801, 2311, 2887,
  3001, 3343, 3391, 4027, 4597, 4663, 5167, 5323, 7207]

def citList : List ℕ := [
  37, 43, 67, 151, 157, 163, 211, 241, 271,
  373, 577, 607, 631, 967, 1087, 1291, 1801, 2311,
  2887, 3001, 3343, 3361, 3391, 3607, 4027, 4597, 4663,
  5167, 5323, 7207]

def citSelect (S : Finset ℕ) : List ℕ :=
  if 41 ∈ S then citFortyOne else citFiftyThree

def citZ (S : Finset ℕ) := (citSelect S).toFinset

-- Round down to millionths, with value one off this short list.
def citData : List (ℕ × ℕ) := [
  (37, 962063), (43, 978421), (67, 986871), (151, 995807),
  (157, 992091), (163, 995493), (211, 995309), (241, 996664),
  (271, 998469), (373, 998124), (577, 999001)]

def citScale (q : ℕ) : ℕ :=
  min 1000000 (max 1 ((citData.lookup q).getD 1000000))

def citB (q : ℕ) : ℚ :=
  if 8192 < q+1 then 1 else (citScale q : ℚ)/1000000

def citBase (_S : Finset ℕ) : ℚ := 906300/1000000

theorem cit_unit (q : ℕ) : 0 < citB q ∧ citB q ≤ 1 := by
  have hi : (citScale q : ℚ) ≤ 1000000 := by
    exact_mod_cast (show citScale q ≤ 1000000 from min_le_left _ _)
  have lo : 0 < citScale q := lt_min (by decide) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  unfold citB
  split
  · exact ⟨zero_lt_one, le_rfl⟩
  exact ⟨by positivity, (div_le_one (by norm_num)).mpr hi⟩

theorem cit_default {q : ℕ} (h : 8192 < q+1) : citB q = 1 := if_pos h

theorem cit_base_pos (_D : Data n S) : 0 < citBase S := by norm_num [citBase]

theorem cit_list (_D : Data n S) : citZ S ⊆ citList.toFinset := by
  intro q h
  rw [citZ, List.mem_toFinset, citSelect] at h
  apply List.mem_toFinset.mpr
  split at h
  · exact (show ∀ p ∈ citFortyOne, p ∈ citList by decide +kernel) q h
  exact (show ∀ p ∈ citFiftyThree, p ∈ citList by decide +kernel) q h

#print axioms cit_unit
#print axioms cit_default
#print axioms cit_base_pos
#print axioms cit_list

end FiveSeedForest
