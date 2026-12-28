import Laurel53Coverage

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

/-- Rows record the key, the price in billionths, a lower bound on the
dyadic valuation of its shift, and the single child witness if needed. -/
def lrwData : List (List (ℕ × ℕ × ℕ × ℕ)) := [
  [(7, 804285199, 3, 0), (13, 918986146, 1, 7), (31, 951783516, 5, 0), (37, 960663537, 1, 0),
   (43, 977318411, 2, 0), (61, 982135398, 1, 31), (67, 985327081, 2, 0), (73, 986556949, 1, 37),
   (103, 989606702, 3, 13), (127, 992683700, 7, 0), (151, 993531737, 3, 0), (157, 990464420, 1, 0),
   (181, 994102659, 1, 7), (211, 993137312, 2, 0)],
  [(223, 995546378, 5, 7), (241, 995901281, 1, 0), (271, 994823801, 4, 0), (307, 995343126, 2, 7),
   (313, 996701918, 1, 157), (373, 997397440, 1, 0), (421, 997701591, 1, 211), (433, 997692837, 1, 7)],
  [(487, 998164681, 3, 61), (541, 998209505, 1, 271), (571, 998351708, 2, 13), (577, 997547335, 1, 0),
   (601, 997650811, 1, 7), (607, 997960484, 5, 0), (613, 998442647, 1, 307), (631, 998631683, 3, 0)],
  [(727, 998224716, 3, 7), (823, 999000448, 3, 103), (853, 998900384, 1, 7), (883, 999011478, 2, 13)],
  [(937, 998543486, 1, 7), (967, 998735714, 3, 0), (991, 999348769, 5, 31), (1021, 999092885, 1, 7),
   (1063, 999274249, 3, 7), (1087, 999509136, 6, 0)],
  [(1117, 999176910, 1, 13), (1153, 999204815, 1, 577), (1201, 999239422, 1, 601), (1213, 999247646, 1, 607),
   (1231, 999473824, 4, 7), (1291, 999368757, 2, 0)],
  [(1447, 999523545, 3, 181), (1453, 999383621, 1, 727), (1483, 999468911, 2, 7)],
  [(1627, 999292727, 2, 37), (1663, 999898845, 7, 13), (1693, 999481067, 1, 7), (1741, 999497334, 1, 13)],
  [(1777, 999508958, 1, 7), (1783, 999653642, 3, 223), (1801, 999516449, 1, 0), (1873, 999537772, 1, 937),
   (1933, 999554328, 1, 967), (1951, 999844715, 5, 61)],
  [(2053, 999584538, 1, 13), (2113, 999598357, 1, 7), (2143, 999890609, 5, 67)],
  [(2287, 999848557, 4, 13), (2293, 999635477, 1, 31), (2311, 999600002, 3, 0)],
  [(2503, 999814854, 3, 313), (2617, 999569823, 1, 7)],
  [(2677, 999697988, 1, 13), (2683, 999770230, 2, 61)],
  [(2887, 999867966, 3, 0), (2953, 999732880, 1, 7), (3001, 999738293, 1, 0)],
  [(3121, 999751098, 1, 7), (3181, 999664212, 1, 37), (3253, 999764092, 1, 1627), (3301, 999768560, 1, 13)],
  [(3343, 999986616, 4, 0), (3373, 999775023, 1, 7), (3391, 1000000000, 6, 0), (3457, 999782223, 1, 7),
   (3463, 999925555, 3, 433)],
  [(3583, 1000000000, 9, 0)],
  [(3793, 999807835, 1, 7), (3847, 999954370, 3, 13), (3967, 1000000000, 7, 0)],
  [(4003, 999893076, 2, 7), (4027, 999841827, 2, 0), (4153, 999830679, 1, 31)],
  [(4297, 999838745, 1, 7), (4327, 999983197, 3, 541), (4423, 999988212, 3, 7)],
  [(4513, 999849879, 1, 37), (4567, 999957279, 3, 571), (4597, 999853927, 1, 0), (4621, 999818280, 1, 2311)],
  [(4663, 999999846, 3, 0), (4831, 1000000000, 5, 0), (4861, 999834302, 1, 13)],
  [(4903, 1000000000, 3, 0), (4957, 999869719, 1, 37), (5023, 1000000000, 5, 0)],
  [(5167, 1000000000, 4, 0), (5233, 999880356, 1, 2617), (5323, 999955006, 2, 0)],
  [(5503, 1000000000, 7, 0)],
  [(5623, 1000000000, 3, 0), (5641, 999894173, 1, 7), (5737, 999897139, 1, 151)],
  [(5791, 1000000000, 5, 0), (5851, 999957922, 2, 7)],
  [],
  [(6277, 999903897, 1, 0), (6343, 1000000000, 3, 0), (6361, 999907052, 1, 3181)],
  [(6571, 999990679, 2, 31)],
  [(6733, 999922917, 1, 7), (6781, 999923968, 1, 3391), (6793, 999924229, 1, 43), (6823, 1000000000, 3, 0)],
  [(6907, 999998081, 2, 157), (6967, 1000000000, 3, 0)],
  [(7207, 1000000000, 3, 0)],
  [],
  [(7573, 999939388, 1, 7), (7591, 1000000000, 3, 0), (7621, 999940220, 1, 37)],
  [(7873, 999944419, 1, 31), (7927, 1000000000, 3, 0), (7933, 999945379, 1, 3967), (7963, 1000000000, 2, 0)],
  [(7993, 999946325, 1, 7), (8017, 999946700, 1, 211), (8053, 999947257, 1, 4027), (8161, 999948900, 1, 7),
   (8167, 1000000000, 3, 0), (8191, 1000000000, 13, 0)],
  [(8287, 1000000000, 5, 0), (8431, 1000000000, 4, 0)],
  [(8581, 999954897, 1, 7)],
  [],
  [(9043, 1000000000, 2, 0)],
  [(9133, 999961939, 1, 4567), (9151, 1000000000, 6, 0), (9157, 999962226, 1, 241), (9241, 999963219, 1, 4621),
   (9283, 1000000000, 2, 0)],
  [(9343, 1000000000, 7, 0), (9397, 999965015, 1, 37)],
  [(9547, 1000000000, 2, 0), (9631, 1000000000, 5, 0), (9661, 999967922, 1, 4831), (9697, 999968307, 1, 13),
   (9721, 999968561, 1, 4861), (9733, 999968688, 1, 31)],
  [(9781, 999969192, 1, 67), (9811, 1000000000, 2, 0)],
  [(10111, 1000000000, 7, 0), (10177, 999973170, 1, 7)],
  [(10267, 1000000000, 2, 0), (10333, 999974653, 1, 5167)],
  [],
  [(10663, 1000000000, 3, 0), (10711, 1000000000, 3, 0), (10867, 1000000000, 2, 0)],
  [],
  [(11173, 999981928, 1, 37), (11257, 999982596, 1, 13)],
  [(11437, 999983994, 1, 7)],
  [(11551, 1000000000, 5, 0), (11593, 999985170, 1, 31), (11617, 999985349, 1, 37), (11701, 999985966, 1, 5851)],
  [(11863, 1000000000, 3, 0), (11923, 1000000000, 2, 0), (11941, 999987684, 1, 7)],
  [(12007, 1000000000, 3, 0)],
  [],
  [(12487, 1000000000, 3, 0), (12553, 999991766, 1, 6277), (12583, 1000000000, 3, 0), (12613, 999992145, 1, 7)],
  [(12721, 999992818, 1, 6361)],
  [],
  [(13183, 1000000000, 7, 0)],
  [(13537, 999997557, 1, 7)],
  [(13567, 1000000000, 8, 0)],
  [(13831, 1000000000, 3, 0), (13873, 999999346, 1, 7), (13903, 1000000000, 4, 0), (13933, 999999656, 1, 6967)],
  []]

def lrwDiscount : List ℕ := [7, 31, 37, 43, 67, 127, 151, 157, 211, 241, 271, 373, 577, 607, 631, 967, 1087, 1291, 1801, 2311, 2887, 3001, 3343, 4027, 4597, 4663, 5323]

def lrwD : Finset ℕ := lrwDiscount.toFinset

def lrwRate : ℚ := 14001/14000

def lrwEntry (q : ℕ) : ℕ × ℕ × ℕ :=
  if q < 14000 then
    (((lrwData[q/222]?).getD []).lookup q).getD (1000000000,1,0)
  else (1000000000,1,0)

def lrwScale (q : ℕ) : ℕ := min 1000000000 (max 1 (lrwEntry q).1)
def lrwExp (q : ℕ) : ℕ := (lrwEntry q).2.1
def lrwWitness (q : ℕ) : ℕ := (lrwEntry q).2.2
def lrwNum (q : ℕ) := 14001^(lrwExp q) * q * 1000000000
def lrwDen (q : ℕ) := 14000^(lrwExp q) * (q+1) * lrwScale q

def lrwW (q : ℕ) : ℚ := (lrwScale q : ℚ)/1000000000
def lrwLeft (q : ℕ) : ℚ := if q ∈ lrwD then lrwW q else 1
def lrwLow (q : ℕ) : ℚ := (lrwNum q : ℚ)/lrwDen q
def lrwBoost (q : ℕ) : ℚ := (lrwRate^branchCost q * ((q:ℚ)/(q+1))) / lrwW q

def lrwChild (p : ℕ) : Prop :=
  2 ≤ p ∧ p ≤ 6967 ∧ (∀ s ∈ [2,11,17,19,53,79], ¬s ∣ p) ∧
  ∀ i ∈ List.range 14, 1 < 6*i+1 → 6*i+1 < p → ¬(6*i+1) ∣ p

instance lrwChildDec (p : ℕ) : Decidable (lrwChild p) := by
  unfold lrwChild
  infer_instance

def lrwRow (q : ℕ) : Prop :=
  2^lrwExp q ∣ q+1 ∧ lrwDen q ≤ lrwNum q ∧
  (lrwScale q = 1000000000 ∨ q = 6277 ∨
   (lrwWitness q = 0 ∧ q ∈ lrwDiscount) ∨
   (lrwWitness q ∣ q+1 ∧ lrwChild (lrwWitness q) ∧
    1000000000 * lrwDen (lrwWitness q) ≤ lrwScale q * lrwNum (lrwWitness q)))

instance lrwRowDec (q : ℕ) : Decidable (lrwRow q) := by
  unfold lrwRow
  infer_instance

theorem lrw_count : lrwDiscount.length = 27 ∧ lrwDiscount.Nodup := by decide +kernel

theorem lrw_rate : 1 ≤ lrwRate := by norm_num [lrwRate]

theorem lrw_bound (q : ℕ) : 0 < lrwScale q ∧ lrwScale q ≤ 1000000000 := by
  unfold lrwScale
  omega

theorem lrw_unit (q : ℕ) : 0 < lrwW q ∧ lrwW q ≤ 1 := by
  have pos := (lrw_bound q).1
  have hi : (lrwScale q : ℚ) ≤ 1000000000 := by exact_mod_cast (lrw_bound q).2
  unfold lrwW
  exact ⟨by positivity, by linarith only [hi]⟩

theorem lrw_large {q : ℕ} (big : 14000 ≤ q) : lrwW q = 1 := by
  rw [lrwW, lrwScale, lrwEntry, if_neg big.not_gt]
  norm_num

#print axioms lrw_count
#print axioms lrw_rate
#print axioms lrw_bound
#print axioms lrw_unit
#print axioms lrw_large

set_option maxHeartbeats 120000000

abbrev lrwRows (i : ℕ) : Prop :=
  ∀ j ∈ List.range 8, ∀ q ∈ lrsBucket (8*i+j), lrwRow q

theorem lrw_rows0 : lrwRows 0 := by decide +kernel
theorem lrw_rows1 : lrwRows 1 := by decide +kernel
theorem lrw_rows2 : lrwRows 2 := by decide +kernel
theorem lrw_rows3 : lrwRows 3 := by decide +kernel
theorem lrw_rows4 : lrwRows 4 := by decide +kernel
theorem lrw_rows5 : lrwRows 5 := by decide +kernel
theorem lrw_rows6 : lrwRows 6 := by decide +kernel
theorem lrw_rows7 : lrwRows 7 := by decide +kernel

theorem lrw_rows {q : ℕ} (hit : q ∈ lrsKeys) : lrwRow q := by
  obtain ⟨b, bm, qm⟩ := List.mem_flatMap.mp hit
  have hi := List.mem_range.mp bm
  have test (i : ℕ) (lt : i < 8) : lrwRows i := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      e|e|e|e|e|e|e|e
    · rw [e]; exact lrw_rows0
    · rw [e]; exact lrw_rows1
    · rw [e]; exact lrw_rows2
    · rw [e]; exact lrw_rows3
    · rw [e]; exact lrw_rows4
    · rw [e]; exact lrw_rows5
    · rw [e]; exact lrw_rows6
    rw [e]; exact lrw_rows7
  have row := test (b/8) (by omega) (b%8) (List.mem_range.mpr (by omega))
  rw [show 8*(b/8)+b%8 = b by omega] at row
  exact row q qm

theorem lrw_pair : 1 ≤ lrwW 6277 * (lrwLow 43 * lrwLow 73) := by decide +kernel

variable {n p r : ℕ} {S W : Finset ℕ}

/-- A proper least prime factor of a witness must be an ordinary child
and hence 1 modulo 6. The short test excludes all such factors. -/
theorem lrw_child (D : Data n S) (shape : S = crlLabels 53) (C : chrClosed n S W)
    (rm : r ∈ W) (dv : p ∣ r+1) (cert : lrwChild p) : p ∈ W := by
  obtain ⟨two, cap, avoid, sieve⟩ := cert
  have pr := Nat.minFac_prime (show p ≠ 1 by omega)
  have hit := Nat.minFac_dvd p
  have out : p.minFac ∉ insert 2 S := by
    intro bad
    rw [shape] at bad
    exact avoid p.minFac (by simpa [crlLabels] using bad) hit
  obtain ⟨ne, miss⟩ := not_or.mp (fun h => out (mem_insert.mpr h))
  have mem := chr_child D C rm pr ne miss (hit.trans dv)
  by_cases same : p.minFac = p
  · rwa [same] at mem
  have np : ¬p.Prime := fun h => same h.minFac_eq
  have sq := Nat.minFac_sq_le_self (show 0 < p by omega) np
  have small : p.minFac < 84 := by
    by_contra! big
    have high := (Nat.pow_le_pow_left big 2).trans sq
    omega
  have rem := (ced_spec D (C.1 mem)).2
  have lt := lt_of_le_of_ne (Nat.le_of_dvd (by omega : 0 < p) hit) same
  have test := sieve (p.minFac/6) (List.mem_range.mpr (by omega))
  rw [show 6*(p.minFac/6)+1 = p.minFac by omega] at test
  exact False.elim (test pr.one_lt lt hit)

#print axioms lrw_rows0
#print axioms lrw_rows1
#print axioms lrw_rows2
#print axioms lrw_rows3
#print axioms lrw_rows4
#print axioms lrw_rows5
#print axioms lrw_rows6
#print axioms lrw_rows7
#print axioms lrw_rows
#print axioms lrw_pair
#print axioms lrw_child

end FiveSeedForest
