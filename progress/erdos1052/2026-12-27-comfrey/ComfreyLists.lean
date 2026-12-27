import ComfreyBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

def cmyZ (S : Finset ℕ) (a : Bool) :=
  (citZ S).filter fun q => a = true → q ≠ 241 ∧ q ≠ 967

-- Round down to millionths, with value one off this short list.
def cmyData : List (ℕ × ℕ) := [
  (37, 960753), (43, 977324), (67, 985503), (151, 993910),
  (157, 990836), (163, 993968), (211, 993421), (241, 996033),
  (271, 995314), (373, 997492), (577, 997737), (607, 998531),
  (631, 998917), (967, 999116), (1291, 999559), (1801, 999611),
  (3001, 999833), (3361, 999869), (4597, 999949)]

def cmyScale (q : ℕ) : ℕ :=
  min 1000000 (max 1 ((cmyData.lookup q).getD 1000000))

def cmyB (q : ℕ) : ℚ :=
  if 8192 < q+1 then 1 else (cmyScale q : ℚ)/1000000

def cmyNum (a : Bool) : ℕ := if a then 893535 else 889204
def cmyBase (a : Bool) : ℚ := (cmyNum a:ℚ)/1000000

theorem cmy_unit (q : ℕ) : 0 < cmyB q ∧ cmyB q ≤ 1 := by
  have hi : (cmyScale q : ℚ) ≤ 1000000 := by
    exact_mod_cast (show cmyScale q ≤ 1000000 from min_le_left _ _)
  have lo : 0 < cmyScale q := lt_min (by decide) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  unfold cmyB
  split
  · exact ⟨zero_lt_one, le_rfl⟩
  exact ⟨by positivity, (div_le_one (by norm_num)).mpr hi⟩

theorem cmy_default {q : ℕ} (h : 8192 < q+1) : cmyB q = 1 := if_pos h

theorem cmy_base_pos (a : Bool) : 0 < cmyBase a := by cases a <;> norm_num [cmyBase, cmyNum]

#print axioms cmy_unit
#print axioms cmy_default
#print axioms cmy_base_pos

end FiveSeedForest
