import ConeflowerComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 82000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

-- False selects weight 1, true selects weight 8192/8191.
def cdrNum (b : Bool) : ℕ := if b then 8192 else 8191

-- Both coefficient columns are measured in millionths.
def cdrData : List (ℕ × ℕ × ℕ) := [
  (7, 570420, 564816), (13, 140840, 131203), (31, 564523, 547634),
  (37, 506010, 495544), (43, 12999, 1601), (61, 129046, 102702),
  (67, 32170, 0), (73, 12020, 0), (103, 126713, 87317),
  (127, 9160, 0), (151, 47586, 7885), (157, 572266, 486092),
  (163, 130682, 65339), (211, 511962, 474302), (241, 39635, 0),
  (271, 565341, 466976), (313, 144532, 10394), (373, 30428, 0),
  (421, 23924, 0), (487, 32367, 0), (541, 130682, 0),
  (577, 509083, 429618), (607, 516448, 425956), (631, 26888, 0),
  (823, 13699, 0), (967, 517858, 382005), (1087, 11442, 0),
  (1153, 18166, 0), (1213, 32895, 0), (1291, 26770, 0),
  (1303, 45455, 0), (1801, 190341, 0), (1933, 35715, 0),
  (2143, 29412, 0), (2311, 882813, 217923), (2503, 156250, 0),
  (2887, 32895, 0), (3001, 127718, 0), (3343, 52632, 0),
  (3361, 52632, 0), (3391, 531250, 86071), (3607, 526316, 59700),
  (4027, 507463, 8424), (4327, 45455, 0), (4597, 21740, 0),
  (4621, 765625, 0), (4663, 45455, 0), (4831, 522728, 1000000),
  (4987, 507813, 0), (5167, 517858, 0), (5323, 45455, 0),
  (5503, 29412, 1000000), (5737, 21740, 0), (6163, 1000000, 0),
  (6277, 526316, 0), (6781, 62500, 0), (6793, 1000000, 0),
  (7207, 35715, 0), (7213, 52632, 0), (7591, 250000, 1000000),
  (8053, 14926, 0), (8191, 526316, 0), (8467, 35715, 0),
  (9157, 506098, 0), (9241, 531250, 0), (9343, 35715, 0),
  (9661, 45455, 0), (9781, 21740, 0), (9973, 15625, 0),
  (10333, 35715, 0), (10657, 625000, 0), (11971, 20409, 0),
  (12553, 52632, 0), (14173, 156250, 0), (14407, 522728, 0),
  (14731, 62500, 0), (15493, 52632, 0), (15583, 35715, 0),
  (16381, 52632, 0), (16411, 52632, 0), (18313, 12196, 0),
  (18481, 62500, 0), (18523, 52632, 0), (18541, 15625, 0),
  (20023, 250000, 0), (20887, 13158, 0), (21313, 250000, 0),
  (23977, 21740, 0), (24007, 21740, 0), (26161, 531250, 0),
  (27271, 531250, 0), (27763, 52632, 0), (28627, 35715, 0),
  (28813, 45455, 0), (46093, 250000, 0), (49057, 17242, 0),
  (52321, 62500, 0), (54541, 62500, 0), (64567, 17242, 0),
  (67927, 62500, 0), (73453, 250000, 0), (92383, 52632, 0),
  (94291, 52632, 0), (95467, 17242, 0), (100003, 52632, 0),
  (110281, 250000, 0), (113383, 250000, 0)]

def cdrKeys : List ℕ := cdrData.map Prod.fst

def cdrScale (b : Bool) (q : ℕ) : ℕ :=
  if b = true ∧ 8192 ≤ q then 0
  else if q ∈ cdrKeys then
    let pair := (cdrData.lookup q).getD (1000000, 1000000)
    min 1000000 (if b then pair.2 else pair.1)
  else 1000000

theorem cdr_bounds (b : Bool) (q : ℕ) : cdrScale b q ≤ 1000000 := by
  unfold cdrScale
  split
  · decide
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem cdr_default (b : Bool) {q : ℕ} (h : q ∉ cdrKeys) :
    cdrScale b q = if b = true ∧ 8192 ≤ q then 0 else 1000000 := by
  rw [cdrScale, if_neg h]

theorem cdr_zero {q : ℕ} (h : 8192 ≤ q) : cdrScale true q = 0 := by
  rw [cdrScale, if_pos ⟨rfl,h⟩]

def cdrTest (b : Bool) (q k v z : ℕ) : Prop :=
  cdrNum b ^ v * (1000000 + z) + k * q * 1000000 * 8191 ^ v ≤
    k * (8191 ^ v * cdrScale b q + q * 1000000 * cdrNum b ^ v)

instance cdrTestDec (b : Bool) (q k v z : ℕ) : Decidable (cdrTest b q k v z) := by
  unfold cdrTest
  infer_instance

theorem cdr_big (b : Bool) {q : ℕ} (h : q ∈ cdrKeys) :
    cdrTest b q 302 1 1000000 := by
  have test : ∀ p ∈ cdrKeys, cdrTest b p 302 1 1000000 := by
    cases b <;> decide +kernel
  exact test q h

def cdrVal (k : ℕ) : ℕ :=
  if k = 128 then 7 else
  if k ∈ [32,224] then 5 else
  if k ∈ [176,272] then 4 else
  if k ∈ [8,56,104,152,248,296] then 3 else
  if k ∈ [44,68,92,116,164,188,212,236,284] then 2 else 1

theorem cdr_val {k : ℕ} (hk : k ∈ [2,8,14,26,32,38,44,56,62,68,74,86,92,98,104,116,122,128,134,146,152,158,164,176,182,188,194,206,212,218,224,236,242,248,254,266,272,278,284,296]) : padicValNat 2 k = cdrVal k := by
  have check : ∀ x ∈ [2,8,14,26,32,38,44,56,62,68,74,86,92,98,104,116,122,128,134,146,152,158,164,176,182,188,194,206,212,218,224,236,242,248,254,266,272,278,284,296], x ≠ 0 ∧ 2^cdrVal x ∣ x ∧ ¬2^(cdrVal x+1) ∣ x := by
    decide
  obtain ⟨pos, hit, miss⟩ := check k hk
  exact le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge
    (fun h => miss ((padicValNat_dvd_iff_le pos).mpr h)))) ((padicValNat_dvd_iff_le pos).mp hit)

def cdrDivs : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,131,137,139,151,157,163,173,181,191,197,199,211,229,233,257,263,269,271,277,283,307,311,317,349,367,409,419,421,431,433,443,457,487,541,547,601,607,659,773,859,977,997]

theorem cdr_small (b : Bool) {q k : ℕ} (h : q ∈ cdrKeys)
    (hk : k ∈ [2,8,14,26,32,38,44,56,62,68,74,86,92,98,104,116,122,128,134,146,152,158,164,176,182,188,194,206,212,218,224,236,242,248,254,266,272,278,284,296]) (h14 : k = 14 → q ≤ 7) (h26 : k = 26 → q ≤ 13)
    (h62 : k = 62 → q < 31) (h74 : k = 74 → q < 37) (h86 : k = 86 → q < 43)
    (hp : (q*k-1).Prime) :
    cdrTest b q k (padicValNat 2 k) (cdrScale b (q*k-1)) := by
  -- Most pairs already pass with the parent coefficient set to its upper bound one.
  have test : ∀ i ∈ [2,8,14,26,32,38,44,56,62,68,74,86,92,98,104,116,122,128,134,146,152,158,164,176,182,188,194,206,212,218,224,236,242,248,254,266,272,278,284,296], ∀ p ∈ cdrKeys,
      cdrTest b p i (cdrVal i) 1000000 ∨
      cdrTest b p i (cdrVal i) (cdrScale b (p*i-1)) ∨
      (i = 14 ∧ 7 < p) ∨ (i = 26 ∧ 13 < p) ∨
      (i = 62 ∧ 31 ≤ p) ∨ (i = 74 ∧ 37 ≤ p) ∨ (i = 86 ∧ 43 ≤ p) ∨
      (∃ d ∈ cdrDivs, 2 ≤ d ∧ d < p*i-1 ∧ d ∣ p*i-1) := by
    cases b <;> decide +kernel
  rw [cdr_val hk]
  rcases test k hk q h with worst|good|⟨eq, gt⟩|⟨eq, gt⟩|⟨eq, ge⟩|⟨eq, ge⟩|⟨eq, ge⟩|bad
  · unfold cdrTest at worst ⊢
    exact le_trans (Nat.add_le_add (Nat.mul_le_mul_left _
      (Nat.add_le_add (le_refl _) (cdr_bounds b (q*k-1)))) (le_refl _)) worst
  · exact good
  · exact (gt.not_ge (h14 eq)).elim
  · exact (gt.not_ge (h26 eq)).elim
  · exact (ge.not_gt (h62 eq)).elim
  · exact (ge.not_gt (h74 eq)).elim
  · exact (ge.not_gt (h86 eq)).elim
  · obtain ⟨d, _, two, lt, hit⟩ := bad
    exact (Nat.not_prime_of_dvd_of_lt hit two lt hp).elim

#print axioms cdr_bounds
#print axioms cdr_default
#print axioms cdr_zero
#print axioms cdr_big
#print axioms cdr_val
#print axioms cdr_small

end FiveSeedForest
