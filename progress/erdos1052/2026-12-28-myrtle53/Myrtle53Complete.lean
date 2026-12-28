import Myrtle53Coverage

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

variable {n p c : ℕ} {S X : Finset ℕ} {b : Bool} {h : ChvVector}
    {M : List (List ℕ)} {C A : List ℕ} {R : List MyxRow}

def myxCover (W : Finset ℕ) (R : List MyxRow) : Prop :=
  ∀ p ∈ W, ∃ C, (p,branchCost p,C) ∈ R ∧ ∀ q ∈ C, q ∈ W ∧ q < p ∧ q ∣ p+1

/-- Keep every row which is allowed by at least one mask, respects
the low branch at 11 and has all its children on the retained list. -/
def myxFilter (b : Bool) (M : List (List ℕ)) (R : List MyxRow) : Prop :=
  R.Pairwise (fun x y => x.1 < y.1) ∧
    ∀ x ∈ myxUniverse, (∃ A ∈ M, x.1 ∉ A) →
      (b = true → 11 ∣ x.1+1 → x.1 = 43 ∨ x.1 = 373) →
      (∀ q ∈ x.2.2, q ∈ R.map Prod.fst) → x ∈ R

instance myxFilterDec (b : Bool) (M : List (List ℕ)) (R : List MyxRow) :
    Decidable (myxFilter b M R) := by
  unfold myxFilter
  infer_instance

theorem myx_sound : ∀ x ∈ myxUniverse, 2^x.2.1 ∣ x.1+1 ∧ ¬2^(x.2.1+1) ∣ x.1+1 ∧
    ∀ q ∈ x.2.2, q.Prime ∧ q ≠ 2 ∧ q ∉ crlLabels 53 ∧ q ∣ x.1+1 := by
  have cert : ∀ x ∈ myxUniverse, 2^x.2.1 ∣ x.1+1 ∧ ¬2^(x.2.1+1) ∣ x.1+1 ∧
      ∀ q ∈ x.2.2, 2 ≤ q ∧ q < 160*160 ∧ (∀ m ∈ List.range 160, 2 ≤ m → m*m ≤ q → ¬m ∣ q) ∧
        q ≠ 2 ∧ q ∉ crlLabels 53 ∧ q ∣ x.1+1 := by
    decide +kernel
  intro x xm
  obtain ⟨hit, miss, kids⟩ := cert x xm
  refine ⟨hit, miss, ?_⟩
  intro q qm
  obtain ⟨lo, hi, test, rest⟩ := kids q qm
  refine ⟨Nat.prime_def_le_sqrt.mpr ⟨lo, ?_⟩, rest⟩
  intro m two le
  exact test m (List.mem_range.mpr (lt_of_le_of_lt le (Nat.sqrt_lt.mpr hi))) two (Nat.le_sqrt.mp le)

theorem myx_item (D : Data n S) (shape : S = crlLabels 53)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (pm : p ∈ kdnOutside n S b) (row : (p,c,C) ∈ myxUniverse) :
    branchCost p = c ∧ ∀ q ∈ C, q ∈ kdnOutside n S b ∧ q < p ∧ q ∣ p+1 := by
  obtain ⟨div, miss, test⟩ := myx_sound _ row
  constructor
  · unfold branchCost
    have pos := Nat.succ_ne_zero p
    exact le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge
      (fun h => miss ((padicValNat_dvd_iff_le pos).mpr h)))) ((padicValNat_dvd_iff_le pos).mp div)
  intro q qm
  obtain ⟨pr, ne, out, dv⟩ := test q qm
  obtain ⟨m, lt⟩ := lvd_child D ha hb pm pr ne (by rwa [shape]) dv
  exact ⟨m, lt, dv⟩

theorem myx_full (D : Data n S) (shape : S = crlLabels 53)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (hit : (h,M) ∈ mmxGroups b) (pick : A ∈ M)
    (dis : Disjoint A.toFinset (kdnOutside n S b)) :
    myxCover ((kdnOutside n S b).filter fun p => p < 58000) myxUniverse := by
  intro p pm
  obtain ⟨member, small⟩ := mem_filter.mp pm
  have mem := myx_cover D shape ha hb hit pick dis member small
  obtain ⟨⟨s,c,L⟩, row, eq⟩ := List.mem_map.mp mem
  change s = p at eq
  subst s
  obtain ⟨cost, all⟩ := myx_item D shape ha hb member row
  refine ⟨L, by rwa [cost], ?_⟩
  intro q qm
  obtain ⟨m, lt, dv⟩ := all q qm
  exact ⟨mem_filter.mpr ⟨m, lt.trans small⟩, lt, dv⟩

theorem myx_filter (full : myxCover X myxUniverse) (pick : A ∈ M)
    (dis : Disjoint A.toFinset X) (low : ∀ p ∈ X, b = true → 11 ∣ p+1 → p = 43 ∨ p = 373)
    (test : myxFilter b M R) : myxCover X R := by
  intro p pm
  induction p using Nat.strong_induction_on with
  | h p ih =>
    obtain ⟨L, row, kids⟩ := full p pm
    have miss : p ∉ A := fun m => disjoint_left.mp dis (List.mem_toFinset.mpr m) pm
    refine ⟨L, test.2 _ row ⟨A, pick, miss⟩ (low p pm) ?_, kids⟩
    intro q qm
    obtain ⟨m, lt, _⟩ := kids q qm
    obtain ⟨F, found, _⟩ := ih q lt m
    exact List.mem_map.mpr ⟨(q,branchCost q,F),found,rfl⟩

theorem myx_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (ha : b = true ↔ n.factorization 11 = 2) :
    let v := chvVector (sourceForest n S 2) 53
    let O := kdnOutside n S b
    let W := O.filter fun p => p < 58000
    ∃ M, (v,M) ∈ mmxGroups b ∧ (∃ A ∈ M, Disjoint A.toFinset O) ∧
      myxCover W myxUniverse ∧ ∀ R, myxFilter b M R → myxCover W R := by
  obtain ⟨M, hit, A, pick, dis⟩ := mnx_complete D large shape cost ha
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha
  have full := myx_full D shape ha hb hit pick dis
  refine ⟨M, hit, ⟨A, pick, dis⟩, full, ?_⟩
  intro R test
  refine myx_filter full pick (dis.mono_right (filter_subset _ _)) ?_ test
  intro p pm on dv
  exact lvd_hit D large (ha.mp on) (mem_of_mem_erase (lvd_sub D b (mem_filter.mp pm).1)) dv

#print axioms myx_sound
#print axioms myx_item
#print axioms myx_full
#print axioms myx_filter
#print axioms myx_complete

end FiveSeedForest
