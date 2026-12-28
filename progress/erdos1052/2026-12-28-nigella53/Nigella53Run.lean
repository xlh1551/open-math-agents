import Nigella53Lists

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- A continuation receives the full residual budget, exact running
fraction and available children. -/
abbrev NglFinish := ℕ → ℕ → ℕ → List ℕ → Bool

/-- A successful prefix test covers both choices whenever the price
bounds allow them. At a viable leaf success requires the continuation. -/
def nglRun (finish : NglFinish) (a d : ℕ) :
    List MyxRow → List ℕ → ℕ → ℕ → ℕ → List ℕ → List (List ℕ) → Bool
  | [], zs, e, x, y, J, _ =>
    nmxCut a d x y zs e || finish (e+11) x y J
  | (p,c,C)::R, zs, e, x, y, J, M =>
    nmxCut a d x y zs e ||
    (nglRun finish a d R zs.tail e x y J M &&
      (nglStop e c p C J M ||
       nglRun finish a d R zs.tail (e-c) (x*p) (y*(p+1)) (nglFree p C J) (nglMasks p M)))

def nglReached (finish : NglFinish) (b : Bool) (h : ChvVector) (L : ℕ) (O : Finset ℕ) : Prop :=
  ∃ (j x y : ℕ) (J : List ℕ) (r : ℚ), gerRep x y r ∧
    nerTail b (fmtBits h) O (nrxPrefix O L) L j r J.toFinset ∧ finish j x y J = true

variable {finish : NglFinish} {b : Bool} {h : ChvVector} {L e x y : ℕ}
    {O : Finset ℕ} {A zs J : List ℕ} {R : List MyxRow} {M : List (List ℕ)} {r : ℚ}

theorem ngl_sound (table : nmxTable L R zs = true) (ok : nerPossible b h L O A R e r J.toFinset)
    (price : gerRep x y r) (pick : A ∈ M)
    (test : nglRun finish (nmxNum b h) (nmxDen b h) R zs e x y J M = true) :
    nglReached finish b h L O := by
  induction R generalizing zs e x y J M r with
  | nil =>
    rw [nglRun, nmx_complete table ok price, Bool.false_or] at test
    exact ⟨e+11, x, y, J, r, price, ner_tail ok, test⟩
  | cons row R ih =>
    obtain ⟨p,c,C⟩ := row
    rw [nglRun, nmx_complete table ok price, Bool.false_or, Bool.and_eq_true] at test
    have tail := nmx_tail table
    rcases ner_split ok with skip|⟨le, miss, kids, take⟩
    · exact ih tail skip price pick test.1
    have keep := ngl_masks pick miss
    have step := test.2
    rw [ngl_stop le keep kids, Bool.false_or] at step
    rw [←ngl_free] at take
    exact ih tail take (nmx_update price p) keep step

def nglCheck (finish : NglFinish) (b : Bool) (h : ChvVector) (M : List (List ℕ)) : Bool :=
  let R := nrxRows 22000 (nmxCatalogue b M)
  nglRun finish (nmxNum b h) (nmxDen b h) R (nmxBuild 22000 R)
    (nrxSlots b (fmtBits h)) 1 1 [] M

theorem ngl_start (pick : A ∈ M)
    (table : nmxTable 22000 R (nmxBuild 22000 R) = true)
    (ok : nerPossible b h 22000 O A R (nrxSlots b (fmtBits h)) 1 ∅)
    (test : nglRun finish (nmxNum b h) (nmxDen b h) R (nmxBuild 22000 R)
      (nrxSlots b (fmtBits h)) 1 1 [] M = true) :
    nglReached finish b h 22000 O :=
  ngl_sound (J := []) (x := 1) (y := 1) table ok (by norm_num [gerRep]) pick test

#print axioms ngl_sound
#print axioms ngl_start

end FiveSeedForest
