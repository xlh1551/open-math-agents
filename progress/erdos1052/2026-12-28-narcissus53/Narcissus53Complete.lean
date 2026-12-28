import Narcissus53Bound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n L : ℕ} {S O : Finset ℕ} {b : Bool} {R : List MyxRow}

def nrxRows (L : ℕ) (R : List MyxRow) := R.filter fun x => decide (x.1 < L)

theorem nrx_sorted (L : ℕ) (asc : R.Pairwise (fun x y => x.1 < y.1)) :
    (nrxRows L R).Pairwise (fun x y => x.1 < y.1) :=
  List.Pairwise.filter _ asc

theorem nrx_cover (small : L ≤ 58000) (full : myxCover (nrxPrefix O 58000) R) :
    myxCover (nrxPrefix O L) (nrxRows L R) := by
  intro p pm
  obtain ⟨mem, lt⟩ := mem_filter.mp pm
  obtain ⟨C, hit, kids⟩ := full p (mem_filter.mpr ⟨mem, lt.trans_le small⟩)
  refine ⟨C, List.mem_filter.mpr ⟨hit, decide_eq_true lt⟩, ?_⟩
  intro q qm
  obtain ⟨member, prior, dv⟩ := kids q qm
  exact ⟨mem_filter.mpr ⟨(mem_filter.mp member).1, prior.trans lt⟩, prior, dv⟩

/-- A single group and compatible mask work for every smaller cutoff.
This permits a different split between prefix and continuation in each
group, while retaining disjointness from all outside primes. -/
theorem nrx_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (ha : b = true ↔ n.factorization 11 = 2) :
    let h := chvVector (sourceForest n S 2) 53
    let O := kdnOutside n S b
    ∃ M, (h,M) ∈ mmxGroups b ∧ (∃ A ∈ M, Disjoint A.toFinset O) ∧
      ∀ L ≤ 58000, nrxTests b h L (nrxPrefix O L) ∧
        ∀ R, myxFilter b M R → myxCover (nrxPrefix O L) (nrxRows L R) ∧
          (nrxRows L R).Pairwise (fun x y => x.1 < y.1) := by
  obtain ⟨M, hit, pick, _, full⟩ := myx_complete D large shape cost ha
  refine ⟨M, hit, pick, ?_⟩
  intro L small
  exact ⟨nrx_tests D large shape cost ha small,
    fun R test => ⟨nrx_cover small (full R test), nrx_sorted L test.1⟩⟩

#print axioms nrx_sorted
#print axioms nrx_cover
#print axioms nrx_complete

end FiveSeedForest
