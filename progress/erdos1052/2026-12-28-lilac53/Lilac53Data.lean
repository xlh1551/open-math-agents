import Laurel53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

/-- The 163 primary coefficients in millionths for support 53, extended
by five entries for the branch in which 31 has no special status. -/
def llbData : List (ℕ × ℕ) :=
  eybData .primary ++
    [(31, 564469), (61, 128938), (487, 31498), (15583, 7935), (1994623, 15625)]

def llbKeys : List ℕ := llbData.map Prod.fst
def llbSmall : List ℕ := llbKeys.filter (fun q => decide (q < 1000))
def llbScale (q : ℕ) : ℕ :=
  if q ∈ llbKeys then
    max 1000 (min 1000000 ((llbData.lookup q).getD 1000000))
  else 1000000

def llbC (q : ℕ) : ℚ := (llbScale q : ℚ)/1000000
def llbY (q : ℕ) : ℚ := ((q:ℚ)-llbC q)/(q+1)
def llbRet (q : ℕ) : ℚ := ((q:ℚ)-llbC q)/q
def llbBoost (q : ℕ) : ℚ := (q:ℚ)/(q-llbC q)
def llbFloor (d : ℕ) : ℚ := ((d:ℚ)-2)/d

theorem llb_size : llbKeys.length = 168 ∧ llbKeys.Nodup ∧ llbSmall.length = 25 := by
  decide +kernel

variable {q : ℕ}

theorem llb_unit (q : ℕ) : 1/1000 ≤ llbC q ∧ llbC q ≤ 1 := by
  have scale : 1000 ≤ llbScale q ∧ llbScale q ≤ 1000000 := by
    unfold llbScale
    split <;> omega
  have lo : (1000:ℚ) ≤ llbScale q := by exact_mod_cast scale.1
  have hi : (llbScale q : ℚ) ≤ 1000000 := by exact_mod_cast scale.2
  unfold llbC
  constructor <;> linarith only [lo, hi]

theorem llb_default (out : q ∉ llbKeys) : llbC q = 1 := by
  rw [llbC, llbScale, if_neg out]
  norm_num

theorem llb_pos (h : 1 < q) : 0 < (q:ℚ)-llbC q :=
  sub_pos.mpr ((llb_unit q).2.trans_lt (by exact_mod_cast h))

theorem llb_y_pos (h : 1 < q) : 0 < llbY q :=
  div_pos (llb_pos h) (by positivity)

theorem llb_ret (h : 1 < q) : 0 < llbRet q ∧ llbRet q ≤ 1 := by
  have qp : 0 < q := by omega
  exact ⟨div_pos (llb_pos h) (by positivity),
   (div_le_one (by positivity : 0 < (q:ℚ))).mpr (by linarith [(llb_unit q).1])⟩

theorem llb_boost (h : 1 < q) : 1 ≤ llbBoost q :=
  (one_le_div (llb_pos h)).mpr (by linarith [(llb_unit q).1])

theorem llb_cancel (h : 1 < q) : llbY q * llbBoost q = (q:ℚ)/(q+1) := by
  unfold llbY llbBoost
  rw [div_mul_div_comm, mul_comm ((q:ℚ)-llbC q), mul_div_mul_right _ _ (llb_pos h).ne']

theorem llb_inverse (h : 1 < q) : llbRet q * llbBoost q = 1 := by
  have qp : 0 < q := by omega
  unfold llbRet llbBoost
  rw [div_mul_div_comm, mul_comm ((q:ℚ)-llbC q),
    div_self (mul_pos (by positivity) (llb_pos h)).ne']

/-- Exactly 25 keys below 1000, giving 300 unordered pairs.
The pair 43,73 needs the exact coefficient at the smallest possible parent. -/
theorem llb_small : ∀ q ∈ llbSmall, ∀ p ∈ llbSmall, q < p →
    if q = 43 ∧ p = 73 then
      llbRet q * llbRet p ≤ llbY 6277 ∧ llbRet q * llbRet p ≤ llbFloor (4*q*p)
    else llbRet q * llbRet p ≤ llbFloor (2*q*p) := by
  decide +kernel

#print axioms llb_size
#print axioms llb_unit
#print axioms llb_default
#print axioms llb_pos
#print axioms llb_y_pos
#print axioms llb_ret
#print axioms llb_boost
#print axioms llb_cancel
#print axioms llb_inverse
#print axioms llb_small

end FiveSeedForest
