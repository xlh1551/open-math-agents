import Anagallis53Search

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 12000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

/-- Split the catalogue once by the numerator at a fixed early depth.
An accepted numerator uses the original traversal for the suffix. -/
def anxFront (K R : ℕ) (gate : ℕ → Bool) (finish : NglFinish) :
    ℕ → List MyxRow → List ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, rows, zs, e, x, y, J =>
    !gate x || zzpRun finish K R rows zs e x y J
  | _f+1, [], zs, e, x, y, J =>
    !gate x || zzpRun finish K R [] zs e x y J
  | f+1, (p,c,C)::rows, zs, e, x, y, J =>
    zzpCut K R x y zs e ||
    (anxFront K R gate finish f rows zs.tail e x y J &&
      (nglStop e c p C J [[]] ||
       anxFront K R gate finish f rows zs.tail (e-c) (x*p) (y*(p+1)) (nglFree p C J)))

def anxEarly (K R f depth : ℕ) (front : ℕ → Bool)
    (gate : ℕ → ℕ → Bool) (permit : ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  anxFront K R front (anxReserve K R f gate permit) depth zzpRows
    (nmxBuild 58000 zzpRows) (38-K) (tgnP trfBase) (tgnQ trfBase) trfKeys

variable {K R e x y : ℕ} {O : Finset ℕ} {rows : List MyxRow}
    {zs J : List ℕ} {r : ℚ}

/-- Follow an actual catalogue selection before choosing the early gate
or the continuation. At the gate the numerator is u. All pieces whose
early gate admits u must reach the same later state if successful. -/
theorem anx_joint (depth : ℕ) (table : nmxTable 58000 rows zs = true)
    (ok : zzpPossible K R O rows e r J.toFinset) (price : gerRep x y r) :
    ∃ (u j a b : ℕ) (A : List ℕ) (s : ℚ), gerRep a b s ∧
      nerTail false 60 O (nrxPrefix O 58000) 58000 j s A.toFinset ∧
      ∀ (gate : ℕ → Bool) (finish : NglFinish), gate u = true →
        anxFront K R gate finish depth rows zs e x y J = true →
        finish j a b A = true := by
  induction depth generalizing rows zs e x y J r with
  | zero =>
    obtain ⟨j,a,b,A,s,rep,state,all⟩ := ali_joint table ok price
    refine ⟨x,j,a,b,A,s,rep,state,?_⟩
    intro gate finish active test
    rw [anxFront,active,Bool.not_true,Bool.false_or] at test
    exact all finish test
  | succ f ih =>
    cases rows with
    | nil =>
      obtain ⟨j,a,b,A,s,rep,state,all⟩ := ali_joint table ok price
      refine ⟨x,j,a,b,A,s,rep,state,?_⟩
      intro gate finish active test
      rw [anxFront,active,Bool.not_true,Bool.false_or] at test
      exact all finish test
    | cons row rows =>
      obtain ⟨p,c,C⟩ := row
      have tail := nmx_tail table
      rcases zzp_split ok with skip|⟨le,kids,take⟩
      · obtain ⟨u,j,a,b,A,s,rep,state,all⟩ := ih tail skip price
        refine ⟨u,j,a,b,A,s,rep,state,?_⟩
        intro gate finish active test
        rw [anxFront,zzp_cut table ok price,Bool.false_or,Bool.and_eq_true] at test
        exact all gate finish active test.1
      have keep : [] ∈ nglMasks p [[]] := ngl_masks (by simp) (by simp)
      rw [←ngl_free] at take
      obtain ⟨u,j,a,b,A,s,rep,state,all⟩ := ih tail take (nmx_update price p)
      refine ⟨u,j,a,b,A,s,rep,state,?_⟩
      intro gate finish active test
      rw [anxFront,zzp_cut table ok price,Bool.false_or,Bool.and_eq_true,
        ngl_stop le keep kids,Bool.false_or] at test
      exact all gate finish active test.2

#print axioms anx_joint

end FiveSeedForest
