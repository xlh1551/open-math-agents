import Statice53Coverage

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

variable {b : Bool} {M : List (List ℕ)} {A : List ℕ} {R : List MyxRow} {X : Finset ℕ}

/-- Keep every row which is allowed by at least one mask, respects
the low branch at 11 and has all its children on the retained list. -/
def stxFilter (b : Bool) (M : List (List ℕ)) (R : List MyxRow) : Prop :=
  R.Pairwise (fun x y => x.1 < y.1) ∧
    ∀ x ∈ stxUniverse, (∃ A ∈ M, x.1 ∉ A) →
      (b = true → 11 ∣ x.1+1 → x.1 = 43 ∨ x.1 = 373) →
      (∀ q ∈ x.2.2, q ∈ R.map Prod.fst) → x ∈ R

instance stxFilterDec (b : Bool) (M : List (List ℕ)) (R : List MyxRow) :
    Decidable (stxFilter b M R) := by
  unfold stxFilter
  infer_instance

theorem stx_filter (full : myxCover X stxUniverse) (pick : A ∈ M)
    (dis : Disjoint A.toFinset X) (low : ∀ p ∈ X, b = true → 11 ∣ p+1 → p = 43 ∨ p = 373)
    (test : stxFilter b M R) : myxCover X R := by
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

/-- Compute a possible catalogue in increasing order, keeping a row only
when every listed child occurs earlier. The filter is checked separately. -/
def stxCatalogue (b : Bool) (M : List (List ℕ)) : List MyxRow :=
  (stxUniverse.foldl (fun (acc : List MyxRow) x =>
    if M.any (fun A => !(A.contains x.1)) &&
        (!b || (x.1+1)%11 != 0 || x.1 == 43 || x.1 == 373) &&
        x.2.2.all (fun q => acc.any (fun v => v.1 == q)) then x::acc else acc) []).reverse

def stxValid (b : Bool) (M : List (List ℕ)) : Bool :=
  let R := stxCatalogue b M
  decide (stxFilter b M R) && nmxTable 22000 R (nmxBuild 22000 R)

abbrev stxReady (b : Bool) (z : SliEntry) : Prop :=
  (if b then 22 else 16) ≤ fmtBits z.1 ∧ fmtBits z.1 ≤ 66 ∧ stxValid b z.2 = true

def stxCheck (more : ℕ → Bool) (f : ℕ) (b : Bool) (h : ChvVector) (M : List (List ℕ)) : Bool :=
  let R := stxCatalogue b M
  nglRun (olvWrap b h (paeRun b more f 22000)) (nmxNum b h) (nmxDen b h) R (nmxBuild 22000 R)
    (nrxSlots b (fmtBits h)) 1 1 [] M

theorem stx_ready75 : stxReady false (sldxExcept,sgoHigh75) := by
  unfold stxReady
  decide +kernel

#print axioms stx_filter
#print axioms stx_ready75

end FiveSeedForest
