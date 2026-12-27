import CornflowerBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

-- Round down to millionths, with value one off this short list.
def cfyData : List (ℕ × ℕ) := [
  (37, 960760), (43, 977474), (67, 985534), (151, 993733),
  (157, 990715), (163, 993746), (211, 993288), (241, 995989),
  (271, 995092), (373, 997447), (577, 997648), (607, 998263),
  (631, 998783), (967, 998938), (1087, 999812), (1291, 999470),
  (1801, 999567), (2311, 999839), (3001, 999788), (3361, 999824),
  (4027, 999993), (4597, 999904)]

def cfyScale (q : ℕ) : ℕ :=
  min 1000000 (max 1 ((cfyData.lookup q).getD 1000000))

def cfyB (q : ℕ) : ℚ :=
  if 8192 < q+1 then 1 else (cfyScale q : ℚ)/1000000

def cfyNum (S : Finset ℕ) (a : Bool) : ℕ :=
  if 41 ∈ S then (if a then 892770 else 888245) else (if a then 892123 else 887601)

def cfyBase (S : Finset ℕ) (a : Bool) : ℚ := (cfyNum S a:ℚ)/1000000

theorem cfy_unit (q : ℕ) : 0 < cfyB q ∧ cfyB q ≤ 1 := by
  have hi : (cfyScale q : ℚ) ≤ 1000000 := by
    exact_mod_cast (show cfyScale q ≤ 1000000 from min_le_left _ _)
  have lo : 0 < cfyScale q := lt_min (by decide) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  unfold cfyB
  split
  · exact ⟨zero_lt_one, le_rfl⟩
  exact ⟨by positivity, (div_le_one (by norm_num)).mpr hi⟩

theorem cfy_default {q : ℕ} (h : 8192 < q+1) : cfyB q = 1 := if_pos h

theorem cfy_base_pos (S : Finset ℕ) (a : Bool) : 0 < cfyBase S a := by
  unfold cfyBase cfyNum
  split_ifs <;> norm_num

#print axioms cfy_unit
#print axioms cfy_default
#print axioms cfy_base_pos

end FiveSeedForest
