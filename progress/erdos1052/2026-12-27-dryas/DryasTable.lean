import DroseraComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 160000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

/-- Each list of exhausted labels admits a separate patch to the binary
coefficients. Unlisted values retain their original Cotinus bounds. -/
def dryMask : ℕ → Finset ℕ
  | 0 => {11,17,53,79}
  | _ => {11,17,19,79}

def dryData : ℕ → List (ℕ × ℕ)
  | 0 => [(7, 570323), (13, 140645), (67, 31290), (103, 125157), (127, 3189),
      (151, 46895), (211, 505862), (271, 563014), (421, 11724), (541, 126028),
      (823, 1250), (1087, 1250), (2143, 1250), (4327, 8224), (4831, 500625),
      (9661, 1250), (39877, 1250), (53887, 500625), (71881, 13158), (77977, 62500),
      (107773, 1250), (657703, 250000)]
  | _ => [(7, 570323), (13, 140645), (67, 31290), (103, 125157), (127, 3215),
      (211, 505862), (271, 562579), (421, 11724), (541, 125157), (607, 500625),
      (631, 1250), (823, 1250), (1087, 1250), (1213, 1250), (2143, 1250),
      (4327, 1250), (10111, 1250), (39877, 9434), (53887, 500625), (71881, 9434),
      (77977, 62500), (107773, 1250), (834181, 500625), (872041, 2359), (955333, 1250),
      (1668361, 1250)]

def drySmall : List ℕ := (List.range 1600).filter fun k => decide (k%6 = 2 ∧ ¬5 ∣ k)

def dryOutside : List ℕ := [7, 13, 23, 29, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787]

def dryDivs : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 61, 71, 73, 79, 89, 97, 107, 139, 151, 173, 181, 223, 227, 233, 467, 557, 571, 2389, 3407, 9791]

def dryKeys (i : ℕ) : List ℕ := (dryData i).map Prod.fst

def dryScale (i q : ℕ) : ℕ :=
  if q ∈ dryKeys i then ((dryData i).lookup q).getD 1000000 else ctiScale false q

abbrev dryRow (i q k : ℕ) : Prop :=
  2000000 ≤ k * dryScale i q ∨
  (∃ s ∈ dryMask i, s ∣ k) ∨
  (∃ p ∈ dryOutside, p ∣ k ∧ (p ≤ q ∨ p%6 ≠ 1)) ∨
  (∃ d ∈ dryDivs, 2 ≤ d ∧ d < q*k-1 ∧ d ∣ q*k-1) ∨
  1000000 + dryScale i (q*k-1) ≤ k * dryScale i q

abbrev dryCheck (i : ℕ) : Prop :=
  dryMask i ⊆ crlLabels 53 ∧
  ∀ q ∈ dryKeys i, 1250 ≤ dryScale i q ∧ dryScale i q ≤ ctiScale false q ∧
    ∀ k ∈ drySmall, dryRow i q k

theorem dry_check : ∀ i ∈ [0,1], dryCheck i := by decide +kernel

theorem dry_small : ∀ k ∈ List.range 1600, k%6 = 2 → ¬5 ∣ k → k ∈ drySmall :=
  fun _ h rem no => List.mem_filter.mpr ⟨h, decide_eq_true ⟨rem,no⟩⟩

theorem dry_outside : ∀ p ∈ dryOutside, Nat.Prime p ∧ p ≠ 2 ∧ p ∉ crlLabels 53 := by decide +kernel

#print axioms dry_check
#print axioms dry_small
#print axioms dry_outside

end FiveSeedForest
