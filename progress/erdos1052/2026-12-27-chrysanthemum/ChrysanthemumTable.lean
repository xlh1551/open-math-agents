import ChiveComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000




-- False selects weight 1, true selects weight 1251/1250.
def chrNum (b : Bool) : ℕ := if b then 1251 else 1250

-- Both coefficient columns are measured in millionths.
def chrData : List (ℕ × ℕ × ℕ) := [
  (7, 570724, 541876), (13, 141448, 94076), (31, 565790, 477539),
  (37, 526316, 470800), (43, 52632, 18274), (61, 131579, 3874),
  (67, 52632, 0), (73, 52632, 0), (103, 131579, 0),
  (127, 52632, 0), (151, 52632, 0), (157, 572266, 374800),
  (163, 131579, 0), (211, 526316, 331600), (241, 52632, 0),
  (271, 565790, 283600), (313, 144532, 0), (373, 52632, 0),
  (421, 52632, 0), (487, 52632, 0), (541, 131579, 0),
  (577, 526316, 38800), (607, 526316, 14800), (631, 52632, 0),
  (823, 52632, 0), (967, 526316, 0), (1087, 52632, 0),
  (1153, 52632, 0), (1213, 52632, 0), (1291, 52632, 0),
  (1303, 52632, 1000000), (1801, 190790, 0), (1933, 52632, 0),
  (2143, 52632, 1000000), (2311, 882813, 0), (2503, 156250, 1000000),
  (2887, 62500, 0), (3001, 131579, 0), (3343, 52632, 0),
  (3361, 52632, 0), (3391, 531250, 0), (3607, 526316, 0),
  (4027, 526316, 0), (4327, 52632, 1000000), (4597, 52632, 0),
  (4621, 765625, 1000000), (4663, 52632, 0), (4831, 526316, 1000000),
  (5167, 526316, 0), (5323, 52632, 0), (6781, 62500, 1000000),
  (7207, 52632, 0), (7213, 52632, 1000000), (8053, 52632, 1000000),
  (8191, 526316, 0), (9241, 531250, 1000000), (9661, 52632, 1000000),
  (10333, 52632, 1000000), (14407, 526316, 1000000), (15583, 52632, 1000000),
  (16381, 52632, 1000000), (18481, 62500, 1000000), (20023, 250000, 1000000),
  (24007, 52632, 1000000), (28813, 52632, 1000000)]

def chrKeys : List ℕ := chrData.map Prod.fst

def chrScale (b : Bool) (q : ℕ) : ℕ :=
  if q ∈ chrKeys then
    let pair := (chrData.lookup q).getD (1000000, 1000000)
    min 1000000 (if b then pair.2 else pair.1)
  else 1000000

theorem chr_bounds (b : Bool) (q : ℕ) : chrScale b q ≤ 1000000 := by
  unfold chrScale
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem chr_default (b : Bool) {q : ℕ} (h : q ∉ chrKeys) :
    chrScale b q = 1000000 := by
  rw [chrScale, if_neg h]

def chrTest (b : Bool) (q k v z : ℕ) : Prop :=
  chrNum b ^ v * (1000000 + z) + k * q * 1000000 * 1250 ^ v ≤
    k * (1250 ^ v * chrScale b q + q * 1000000 * chrNum b ^ v)

instance chrTestDec (b : Bool) (q k v z : ℕ) : Decidable (chrTest b q k v z) := by
  unfold chrTest
  infer_instance

theorem chr_big (b : Bool) {q : ℕ} (h : q ∈ chrKeys) :
    chrTest b q 38 1 1000000 := by
  have test : ∀ p ∈ chrKeys, chrTest b p 38 1 1000000 := by
    cases b <;> decide +kernel
  exact test q h

def chrVal (k : ℕ) : ℕ := if k = 8 then 3 else if k = 32 then 5 else 1

theorem chr_val {k : ℕ} (hk : k ∈ [2,8,14,26,32]) : padicValNat 2 k = chrVal k := by
  have check : ∀ x ∈ [2,8,14,26,32], x ≠ 0 ∧ 2^chrVal x ∣ x ∧ ¬2^(chrVal x+1) ∣ x := by
    decide
  obtain ⟨pos, hit, miss⟩ := check k hk
  exact le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge
    (fun h => miss ((padicValNat_dvd_iff_le pos).mpr h)))) ((padicValNat_dvd_iff_le pos).mp hit)

def chrDivs : List ℕ := [5,7,11,13,17,19,23,29,31,41,47,61,71,97,109,131,139,173,181,211]

theorem chr_small (b : Bool) {q k : ℕ} (h : q ∈ chrKeys)
    (hk : k ∈ [2,8,14,26,32]) (h14 : k = 14 → q ≤ 7) (h26 : k = 26 → q ≤ 13)
    (hp : (q*k-1).Prime) :
    chrTest b q k (padicValNat 2 k) (chrScale b (q*k-1)) := by
  have test : ∀ i ∈ [2,8,14,26,32], ∀ p ∈ chrKeys,
      chrTest b p i (chrVal i) (chrScale b (p*i-1)) ∨
      (i = 14 ∧ 7 < p) ∨ (i = 26 ∧ 13 < p) ∨
      (∃ d ∈ chrDivs, 2 ≤ d ∧ d < p*i-1 ∧ d ∣ p*i-1) := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel
  rw [chr_val hk]
  rcases test k hk q h with good|⟨eq, gt⟩|⟨eq, gt⟩|bad
  · exact good
  · exact (gt.not_ge (h14 eq)).elim
  · exact (gt.not_ge (h26 eq)).elim
  · obtain ⟨d, _, two, lt, hit⟩ := bad
    exact (Nat.not_prime_of_dvd_of_lt hit two lt hp).elim

#print axioms chr_bounds
#print axioms chr_default
#print axioms chr_big
#print axioms chr_val
#print axioms chr_small

end FiveSeedForest
