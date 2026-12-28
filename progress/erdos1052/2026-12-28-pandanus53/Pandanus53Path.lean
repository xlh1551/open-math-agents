import Pandanus53Fermat

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

/-- Unprocessed rows, packed table, remaining budget, running numerator
and denominator, free children, and the live masks. -/
abbrev PnxNode :=
  List MyxRow × List ℕ × ℕ × ℕ × ℕ × List ℕ × List (List ℕ)

def pnxValue (finish : NglFinish) (a d : ℕ) : Option PnxNode → Bool
  | none => true
  | some (R,zs,e,x,y,J,M) => nglRun finish a d R zs e x y J M

/-- A blocked branch has already been discharged. At a leaf, splitting
again leaves the whole continuation obligation intact. -/
def pnxStep (a d : ℕ) (bit : Bool) : Option PnxNode → Option PnxNode
  | none => none
  | some ([],zs,e,x,y,J,M) => some ([],zs,e,x,y,J,M)
  | some ((p,c,C)::R,zs,e,x,y,J,M) =>
    if nmxCut a d x y zs e then none
    else if bit then
      if nglStop e c p C J M then none
      else some (R,zs.tail,e-c,x*p,y*(p+1),nglFree p C J,nglMasks p M)
    else some (R,zs.tail,e,x,y,J,M)

/-- Paths are stored in reverse order, with false for skip and true
for take. The first choice in the search is the last entry of a path. -/
def pnxAt (b : Bool) (h : ChvVector) (M : List (List ℕ)) : List Bool → Option PnxNode
  | [] =>
    let R := nrxRows 22000 (nmxCatalogue b M)
    some (R,nmxBuild 22000 R,nrxSlots b (fmtBits h),1,1,[],M)
  | bit::path => pnxStep (nmxNum b h) (nmxDen b h) bit (pnxAt b h M path)

def pnxPart (finish : NglFinish) (b : Bool) (h : ChvVector) (M : List (List ℕ))
    (path : List Bool) : Bool :=
  pnxValue finish (nmxNum b h) (nmxDen b h) (pnxAt b h M path)

variable {finish : NglFinish} {a d : ℕ} {node : Option PnxNode}
    {b : Bool} {h : ChvVector} {M : List (List ℕ)} {path : List Bool}

theorem pnx_step (skip : pnxValue finish a d (pnxStep a d false node) = true)
    (take : pnxValue finish a d (pnxStep a d true node) = true) :
    pnxValue finish a d node = true := by
  cases node with
  | none => rfl
  | some s =>
    obtain ⟨R,zs,e,x,y,J,live⟩ := s
    cases R with
    | nil => exact skip
    | cons row R =>
      obtain ⟨p,c,C⟩ := row
      rw [pnxValue, nglRun]
      cases cut : nmxCut a d x y zs e with
      | true => rfl
      | false =>
        rw [Bool.false_or, Bool.and_eq_true]
        constructor
        · simpa [pnxStep, cut, pnxValue] using skip
        cases stop : nglStop e c p C J live with
        | true => rfl
        | false =>
          rw [Bool.false_or]
          simpa [pnxStep, cut, stop, pnxValue] using take

theorem pnx_part (skip : pnxPart finish b h M (false::path) = true)
    (take : pnxPart finish b h M (true::path) = true) :
    pnxPart finish b h M path = true :=
  pnx_step (node := pnxAt b h M path) skip take

theorem pnx_start (test : pnxPart finish b h M [] = true) :
    nglCheck finish b h M = true := test

#print axioms pnx_step
#print axioms pnx_part
#print axioms pnx_start

end FiveSeedForest
