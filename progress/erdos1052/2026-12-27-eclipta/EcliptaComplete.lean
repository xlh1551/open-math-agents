import EcliptaSieve

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {b : Bool} {V X S : Finset ℕ} {n p c : ℕ} {v : ChvVector} {C : List ℕ}

theorem ecl_sound : ∀ a ∈ eclUniverse, 2^a.2.1 ∣ a.1+1 ∧ ¬2^(a.2.1+1) ∣ a.1+1 ∧
    ∀ q ∈ a.2.2, q.Prime ∧ q ≠ 2 ∧ q ∉ crlLabels 53 ∧ q ∣ a.1+1 := by
  have cert : ∀ a ∈ eclUniverse, 2^a.2.1 ∣ a.1+1 ∧ ¬2^(a.2.1+1) ∣ a.1+1 ∧
      ∀ q ∈ a.2.2, 2 ≤ q ∧ q < 160*160 ∧ (∀ m ∈ List.range 160, 2 ≤ m → m*m ≤ q → ¬m ∣ q) ∧
        q ≠ 2 ∧ q ∉ crlLabels 53 ∧ q ∣ a.1+1 := by
    decide +kernel
  intro a am
  obtain ⟨hit, miss, kids⟩ := cert a am
  refine ⟨hit, miss, ?_⟩
  intro q qm
  obtain ⟨lo, hi, test, rest⟩ := kids q qm
  refine ⟨Nat.prime_def_le_sqrt.mpr ⟨lo, ?_⟩, rest⟩
  intro m two le
  exact test m (List.mem_range.mpr (lt_of_le_of_lt le (Nat.sqrt_lt.mpr hi))) two (Nat.le_sqrt.mp le)

theorem ecl_filter (b : Bool) : ∀ x ∈ dryRows b,
    let L := eclRows b x.2
    L.Pairwise (fun a b => a.1 < b.1) ∧
      ∀ a ∈ eclUniverse, a.1 ∉ x.2 → (b = true → 11 ∣ a.1+1 → a.1 = 43 ∨ a.1 = 373) →
        (∀ q ∈ a.2.2, q ∈ L.map Prod.fst) → a ∈ L := by
  intro x row
  cases b
  · change x ∈ dryHigh at row
    rw [dryHigh, List.mem_singleton] at row
    subst x
    decide +kernel
  change x ∈ dryLow at row
  simp only [dryLow, List.mem_cons, List.not_mem_nil, or_false] at row
  rcases row with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem ecl_item (good : eclGood b V X) (pm : p ∈ X) (row : (p,c,C) ∈ eclUniverse) :
    branchCost p = c ∧ ∀ q ∈ C, q ∈ X ∧ q < p ∧ q ∣ p+1 := by
  obtain ⟨div, miss, test⟩ := ecl_sound _ row
  constructor
  · unfold branchCost
    have pos := Nat.succ_ne_zero p
    exact le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge
      (fun h => miss ((padicValNat_dvd_iff_le pos).mpr h)))) ((padicValNat_dvd_iff_le pos).mp div)
  intro q qm
  obtain ⟨pr, ne, out, dv⟩ := test q qm
  obtain ⟨m, lt, _⟩ := (good p pm).2.2.2.2.2.2.2 q pr ne out dv
  exact ⟨m, lt, dv⟩

/-- The test records all rows enabled by the dry terminal exclusions and
by the presence of their smaller children. -/
theorem ecl_cover (hit : (v,V) ∈ dryRows b) (good : eclGood b V X) :
    eclCover X (eclRows b V) := by
  intro p pm
  induction p using Nat.strong_induction_on with
  | h p ih =>
    obtain ⟨⟨s,c,C⟩, row, eq⟩ := List.mem_map.mp (ecl_universe good p pm)
    change s = p at eq
    subst s
    obtain ⟨cost, all⟩ := ecl_item good pm row
    refine ⟨C, ?_, all⟩
    rw [cost]
    obtain ⟨_, _, _, _, _, miss, low, _⟩ := good p pm
    apply (ecl_filter b _ hit).2 _ row miss low
    intro q qm
    obtain ⟨m, lt, _⟩ := all q qm
    obtain ⟨D, mem, _⟩ := ih q lt m
    exact List.mem_map.mpr ⟨(q,branchCost q,D),mem,rfl⟩

theorem ecl_table (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11) (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    let V := cedPaid n S ∩ ctoFiftyThree.toFinset
    let X := csmW n S b (deuBig n S)
    let v := chvVector (sourceForest n S 2) 53
    let L := eclRows b V
    (v,V) ∈ dryRows b ∧ ecpTests b v X ∧ eclSep X ∧ eclCover X L ∧
      L.Pairwise (fun a b => a.1 < b.1) := by
  intro V X v L
  have hit := dry_table D large cost hb
  exact ⟨hit, ecp_tests D large cost hb, ecl_sep D b, ecl_cover hit (ecl_good D large cost hb),
    (ecl_filter b _ hit).1⟩

#print axioms ecl_sound
#print axioms ecl_filter
#print axioms ecl_item
#print axioms ecl_cover
#print axioms ecl_table

end FiveSeedForest
