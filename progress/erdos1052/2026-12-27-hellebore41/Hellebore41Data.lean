import Hibiscus41Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

/-- The 165 primary coefficients in millionths for support 41. -/
def hlbData : List (ℕ × ℕ) := [
  (7, 570321), (13, 140641), (31, 564469), (37, 503911), (43, 7821), (61, 128938),
  (67, 31282), (73, 7821), (103, 125125), (127, 1203), (151, 46891), (157, 571414),
  (163, 125978), (241, 33463), (271, 562563), (313, 142827), (373, 20796), (487, 31498),
  (541, 125125), (577, 503911), (607, 500500), (631, 10568), (823, 1000), (967, 500912),
  (1087, 1000), (1153, 7821), (1213, 1000), (1291, 7844), (1303, 7821), (1933, 1823),
  (2143, 1000), (2311, 880982), (2503, 142609), (2887, 31282), (3001, 125125), (3343, 1000),
  (3361, 1000), (3607, 500500), (4327, 1000), (4597, 1000), (4621, 761963), (4831, 500500),
  (5167, 500500), (5323, 1000), (5503, 1000), (5737, 1000), (6277, 503968), (6793, 1000),
  (7213, 1000), (8191, 500500), (9157, 500500), (9241, 523926), (9343, 1000), (9661, 1000),
  (10111, 1000), (10333, 1000), (11551, 1000), (11971, 8301), (12007, 1000), (12553, 7935),
  (13903, 1000), (14173, 144532), (14431, 1000), (15583, 7935), (16381, 1000), (16411, 15625),
  (17137, 500500), (18313, 1000), (18481, 47852), (19843, 1000), (20023, 140870), (21487, 1000),
  (22303, 1000), (23977, 1000), (24007, 1000), (24547, 31739), (27763, 1000), (32911, 187563),
  (34273, 1000), (34543, 156250), (41983, 1000), (46093, 125125), (49057, 1000), (49927, 39063),
  (53503, 125125), (53791, 753907), (57037, 500500), (57331, 753907), (57727, 3907), (71257, 1000),
  (73453, 125125), (76471, 562563), (78607, 1000), (80263, 1000), (83311, 3907), (92383, 1000),
  (105943, 125125), (107581, 507813), (109141, 3907), (113383, 156250), (114073, 1000), (114661, 507813),
  (117127, 1000), (131071, 62500), (147583, 1000), (152941, 125125), (160183, 126954), (165247, 3907),
  (166783, 1000), (168673, 1000), (184831, 531250), (189583, 126954), (203977, 62500), (208657, 1000),
  (211723, 1000), (215161, 15625), (229321, 15625), (237157, 1000), (241603, 125125), (255511, 1000),
  (260677, 1000), (263287, 500500), (276343, 250000), (279751, 3907), (285031, 1000), (305413, 1000),
  (317011, 250000), (317503, 1000), (368743, 1000), (369661, 62500), (392767, 1000), (408271, 250000),
  (428023, 1000), (432343, 1000), (503233, 250000), (524287, 500500), (526573, 1000), (561373, 1000),
  (582691, 1000), (587623, 1000), (591391, 531250), (650011, 500500), (671743, 1000), (702847, 507813),
  (730591, 531250), (739327, 1000), (785503, 15625), (847543, 1000), (867577, 62500), (907063, 250000),
  (947263, 15625), (995587, 1000), (1048573, 1000), (1182781, 62500), (1223527, 1000), (1281463, 15625),
  (1300021, 1000), (1405693, 15625), (1461181, 62500), (1516663, 15625), (1532287, 62500), (1597663, 250000),
  (1606783, 15625), (1932823, 1000), (1994623, 15625)]

def hlbKeys : List ℕ := hlbData.map Prod.fst
def hlbSmall : List ℕ := hlbKeys.filter (fun q => decide (q < 1000))
def hlbScale (q : ℕ) : ℕ :=
  if q ∈ hlbKeys then
    max 1000 (min 1000000 ((hlbData.lookup q).getD 1000000))
  else 1000000

def hlbC (q : ℕ) : ℚ := (hlbScale q : ℚ)/1000000
def hlbY (q : ℕ) : ℚ := ((q:ℚ)-hlbC q)/(q+1)
def hlbRet (q : ℕ) : ℚ := ((q:ℚ)-hlbC q)/q
def hlbBoost (q : ℕ) : ℚ := (q:ℚ)/(q-hlbC q)
def hlbFloor (d : ℕ) : ℚ := ((d:ℚ)-2)/d

variable {q : ℕ}

theorem hlb_unit (q : ℕ) : 1/1000 ≤ hlbC q ∧ hlbC q ≤ 1 := by
  have scale : 1000 ≤ hlbScale q ∧ hlbScale q ≤ 1000000 := by
    unfold hlbScale
    split <;> omega
  have lo : (1000:ℚ) ≤ hlbScale q := by exact_mod_cast scale.1
  have hi : (hlbScale q : ℚ) ≤ 1000000 := by exact_mod_cast scale.2
  unfold hlbC
  constructor <;> linarith only [lo, hi]

theorem hlb_default (out : q ∉ hlbKeys) : hlbC q = 1 := by
  rw [hlbC, hlbScale, if_neg out]
  norm_num

theorem hlb_pos (h : 1 < q) : 0 < (q:ℚ)-hlbC q :=
  sub_pos.mpr ((hlb_unit q).2.trans_lt (by exact_mod_cast h))

theorem hlb_y_pos (h : 1 < q) : 0 < hlbY q :=
  div_pos (hlb_pos h) (by positivity)

theorem hlb_ret (h : 1 < q) : 0 < hlbRet q ∧ hlbRet q ≤ 1 := by
  have qp : 0 < q := by omega
  exact ⟨div_pos (hlb_pos h) (by positivity),
   (div_le_one (by positivity : 0 < (q:ℚ))).mpr (by linarith [(hlb_unit q).1])⟩

theorem hlb_boost (h : 1 < q) : 1 ≤ hlbBoost q :=
  (one_le_div (hlb_pos h)).mpr (by linarith [(hlb_unit q).1])

theorem hlb_cancel (h : 1 < q) : hlbY q * hlbBoost q = (q:ℚ)/(q+1) := by
  unfold hlbY hlbBoost
  rw [div_mul_div_comm, mul_comm ((q:ℚ)-hlbC q), mul_div_mul_right _ _ (hlb_pos h).ne']

theorem hlb_inverse (h : 1 < q) : hlbRet q * hlbBoost q = 1 := by
  have qp : 0 < q := by omega
  unfold hlbRet hlbBoost
  rw [div_mul_div_comm, mul_comm ((q:ℚ)-hlbC q),
    div_self (mul_pos (by positivity) (hlb_pos h)).ne']

/-- Exactly 24 keys below 1000, giving 276 unordered pairs.
The pair 43,73 needs the exact coefficient at the smallest possible parent. -/
theorem hlb_small : ∀ q ∈ hlbSmall, ∀ p ∈ hlbSmall, q < p →
    if q = 43 ∧ p = 73 then
      hlbRet q * hlbRet p ≤ hlbY 6277 ∧ hlbRet q * hlbRet p ≤ hlbFloor (4*q*p)
    else hlbRet q * hlbRet p ≤ hlbFloor (2*q*p) := by
  decide +kernel

#print axioms hlb_unit
#print axioms hlb_default
#print axioms hlb_pos
#print axioms hlb_y_pos
#print axioms hlb_ret
#print axioms hlb_boost
#print axioms hlb_cancel
#print axioms hlb_inverse
#print axioms hlb_small

end FiveSeedForest
