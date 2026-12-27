import ColeusComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

-- False selects weight 1, true selects weight 6000/5999.
def cmbNum (b : Bool) : ℕ := if b then 6000 else 5999

-- Both coefficient columns are measured in millionths.
def cmbData : List (ℕ × ℕ × ℕ) := [
  (7, 570463, 562807), (13, 140926, 127759), (31, 564523, 542201),
  (37, 509616, 497450), (43, 23827, 12067), (61, 129046, 94553),
  (67, 32170, 8066), (73, 19231, 7066), (103, 127404, 73546),
  (127, 21960, 0), (151, 47586, 1150), (157, 572266, 473913),
  (163, 130682, 43536), (211, 511962, 464911), (241, 39780, 0),
  (271, 565341, 454910), (313, 144532, 0), (373, 30428, 0),
  (421, 23924, 0), (487, 32367, 0), (541, 130682, 0),
  (577, 509616, 403901), (607, 516448, 398900), (631, 26888, 0),
  (823, 19231, 0), (967, 517858, 338890), (1087, 19231, 0),
  (1153, 19231, 0), (1213, 32895, 0), (1291, 26928, 0),
  (1303, 45455, 0), (1801, 190341, 0), (1933, 35715, 0),
  (2143, 29412, 1000000), (2311, 882813, 114853), (2503, 156250, 0),
  (2887, 32895, 0), (3001, 129033, 0), (3181, 763158, 0),
  (3343, 52632, 0), (3361, 52632, 0), (3391, 531250, 0),
  (3607, 526316, 0), (3697, 1000000, 0), (4027, 509616, 0),
  (4153, 128379, 0), (4327, 45455, 1000000), (4597, 21740, 0),
  (4621, 765625, 0), (4663, 45455, 0), (4831, 522728, 1000000),
  (4957, 1000000, 0), (5167, 517858, 0), (5323, 45455, 0),
  (5737, 27028, 0), (6277, 526316, 0), (6361, 526316, 0),
  (6781, 62500, 0), (7207, 35715, 0), (7213, 52632, 0),
  (7873, 128379, 0), (8053, 19231, 0), (8191, 526316, 0),
  (9157, 511628, 0), (9241, 531250, 0), (9397, 625000, 0),
  (9661, 45455, 0), (10333, 35715, 0), (12553, 52632, 0),
  (12721, 52632, 0), (14173, 156250, 0), (14407, 522728, 0),
  (15583, 35715, 0), (16381, 52632, 0), (16411, 52632, 0),
  (18313, 23256, 0), (18481, 62500, 0), (18523, 52632, 0),
  (18793, 250000, 0), (20023, 250000, 0), (20887, 23256, 0),
  (23977, 21740, 0), (24007, 32259, 0), (27271, 531250, 0),
  (27763, 52632, 0), (28627, 35715, 0), (28813, 45455, 0),
  (31153, 52632, 0), (33223, 27028, 0), (46093, 250000, 0),
  (49057, 23256, 0), (54541, 62500, 0), (60901, 45455, 0),
  (62983, 27028, 0), (64567, 19231, 0), (67927, 62500, 0),
  (73453, 250000, 0), (92383, 52632, 0), (93481, 52632, 0),
  (94291, 52632, 0), (100003, 52632, 0), (113383, 250000, 0)]

def cmbKeys : List ℕ := cmbData.map Prod.fst

def cmbScale (b : Bool) (q : ℕ) : ℕ :=
  if b = true ∧ 6000 ≤ q then 0
  else if q ∈ cmbKeys then
    let pair := (cmbData.lookup q).getD (1000000, 1000000)
    min 1000000 (if b then pair.2 else pair.1)
  else 1000000

theorem cmb_bounds (b : Bool) (q : ℕ) : cmbScale b q ≤ 1000000 := by
  unfold cmbScale
  split
  · decide
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem cmb_default (b : Bool) {q : ℕ} (h : q ∉ cmbKeys) :
    cmbScale b q = if b = true ∧ 6000 ≤ q then 0 else 1000000 := by
  rw [cmbScale, if_neg h]

theorem cmb_zero {q : ℕ} (h : 6000 ≤ q) : cmbScale true q = 0 := by
  rw [cmbScale, if_pos ⟨rfl,h⟩]

def cmbTest (b : Bool) (q k v z : ℕ) : Prop :=
  cmbNum b ^ v * (1000000 + z) + k * q * 1000000 * 5999 ^ v ≤
    k * (5999 ^ v * cmbScale b q + q * 1000000 * cmbNum b ^ v)

instance cmbTestDec (b : Bool) (q k v z : ℕ) : Decidable (cmbTest b q k v z) := by
  unfold cmbTest
  infer_instance

theorem cmb_big (b : Bool) {q : ℕ} (h : q ∈ cmbKeys) :
    cmbTest b q 104 1 1000000 := by
  have test : ∀ p ∈ cmbKeys, cmbTest b p 104 1 1000000 := by
    cases b <;> decide +kernel
  exact test q h

def cmbVal (k : ℕ) : ℕ :=
  if k = 32 then 5 else if k ∈ [8,56] then 3 else if k ∈ [44,68,92] then 2 else 1

theorem cmb_val {k : ℕ} (hk : k ∈ [2,8,14,26,32,38,44,56,62,68,74,86,92,98]) : padicValNat 2 k = cmbVal k := by
  have check : ∀ x ∈ [2,8,14,26,32,38,44,56,62,68,74,86,92,98], x ≠ 0 ∧ 2^cmbVal x ∣ x ∧ ¬2^(cmbVal x+1) ∣ x := by
    decide
  obtain ⟨pos, hit, miss⟩ := check k hk
  exact le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge
    (fun h => miss ((padicValNat_dvd_iff_le pos).mpr h)))) ((padicValNat_dvd_iff_le pos).mp hit)

def cmbDivs : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,97,101,103,107,109,131,139,149,157,173,181,191,197,211,229,233,257,263,277,307,311,349,367,383,409,419,457,487,541,773,881,1361]

theorem cmb_small (b : Bool) {q k : ℕ} (h : q ∈ cmbKeys)
    (hk : k ∈ [2,8,14,26,32,38,44,56,62,68,74,86,92,98]) (h14 : k = 14 → q ≤ 7) (h26 : k = 26 → q ≤ 13)
    (hp : (q*k-1).Prime) :
    cmbTest b q k (padicValNat 2 k) (cmbScale b (q*k-1)) := by
  have test : ∀ i ∈ [2,8,14,26,32,38,44,56,62,68,74,86,92,98], ∀ p ∈ cmbKeys,
      cmbTest b p i (cmbVal i) (cmbScale b (p*i-1)) ∨
      (i = 14 ∧ 7 < p) ∨ (i = 26 ∧ 13 < p) ∨
      (∃ d ∈ cmbDivs, 2 ≤ d ∧ d < p*i-1 ∧ d ∣ p*i-1) := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel
  rw [cmb_val hk]
  rcases test k hk q h with good|⟨eq, gt⟩|⟨eq, gt⟩|bad
  · exact good
  · exact (gt.not_ge (h14 eq)).elim
  · exact (gt.not_ge (h26 eq)).elim
  · obtain ⟨d, _, two, lt, hit⟩ := bad
    exact (Nat.not_prime_of_dvd_of_lt hit two lt hp).elim

#print axioms cmb_bounds
#print axioms cmb_default
#print axioms cmb_zero
#print axioms cmb_big
#print axioms cmb_val
#print axioms cmb_small

end FiveSeedForest
