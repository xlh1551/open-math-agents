import Ziziphus53Price

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

/-- Skip the row or take it if its cost fits and all its listed children
are free. The continuation receives the whole remaining budget. -/
def zzpRun (finish : NglFinish) (K R : ℕ) :
    List MyxRow → List ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | [], zs, e, x, y, J =>
    zzpCut K R x y zs e || finish (e+K) x y J
  | (p,c,C)::rows, zs, e, x, y, J =>
    zzpCut K R x y zs e ||
    (zzpRun finish K R rows zs.tail e x y J &&
      (nglStop e c p C J [[]] ||
       zzpRun finish K R rows zs.tail (e-c) (x*p) (y*(p+1)) (nglFree p C J)))

def zzpRoot (finish : NglFinish) (K R : ℕ) : Bool :=
  zzpRun finish K R zzpRows (nmxBuild 58000 zzpRows) (38-K)
    (tgnP trfBase) (tgnQ trfBase) trfKeys

def zzpReached (finish : NglFinish) (O : Finset ℕ) : Prop :=
  ∃ (j x y : ℕ) (J : List ℕ) (r : ℚ), gerRep x y r ∧
    nerTail false 60 O (nrxPrefix O 58000) 58000 j r J.toFinset ∧ finish j x y J = true

variable {finish : NglFinish} {n K R k e x y : ℕ} {S O : Finset ℕ}
    {rows : List MyxRow} {zs J : List ℕ} {r : ℚ}

theorem zzp_sound (table : nmxTable 58000 rows zs = true)
    (ok : zzpPossible K R O rows e r J.toFinset) (price : gerRep x y r)
    (test : zzpRun finish K R rows zs e x y J = true) :
    zzpReached finish O := by
  induction rows generalizing zs e x y J r with
  | nil =>
    rw [zzpRun, zzp_cut table ok price, Bool.false_or] at test
    exact ⟨e+K, x, y, J, r, price, zzp_leaf ok, test⟩
  | cons row rows ih =>
    obtain ⟨p,c,C⟩ := row
    rw [zzpRun, zzp_cut table ok price, Bool.false_or, Bool.and_eq_true] at test
    have tail := nmx_tail table
    rcases zzp_split ok with skip|⟨le, kids, take⟩
    · exact ih tail skip price test.1
    have keep : [] ∈ nglMasks p [[]] := ngl_masks (by simp) (by simp)
    have step := test.2
    rw [ngl_stop le keep kids, Bool.false_or] at step
    rw [←ngl_free] at take
    exact ih tail take (nmx_update price p) step

theorem zzp_reached (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (cut : 58000 ≤ R)
    (many : k < ((kdnOutside n S false \ trfBase).filter fun p => R ≤ p).card)
    (test : zzpRoot finish (k+1) R = true) :
    zzpReached finish (kdnOutside n S false) :=
  zzp_sound (J := trfKeys) zzp_table
    (zzp_start D large cost at60 (zzp_tests D large cost at60 cut many)) (tgn_price trfBase) test

#print axioms zzp_sound
#print axioms zzp_reached

end FiveSeedForest
