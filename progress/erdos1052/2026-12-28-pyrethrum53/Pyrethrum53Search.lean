import Pyrethrum53Tier

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {f x lo top c j u v : ℕ} {V J : List ℕ} {test : ℕ → Bool}
    {C : List PnxKey} {t : PnxKey} {h : ChvVector} {path : List Bool}

/-- If every complete candidate in the interval succeeds, so does
the generator. Zero fuel must be ruled out throughout the recursion. -/
theorem pyt_clear (good : ∀ q ∈ V, 2 ≤ q) (inside : x ≤ top) (room : top < x*2^f)
    (accept : ∀ y : ℕ, lo < y → y ≤ top → test y = true) :
    oxsGen test lo top f x V = true := by
  induction f generalizing x V with
  | zero =>
    rw [pow_zero,mul_one] at room
    exact (room.not_ge inside).elim
  | succ f ih =>
    rw [oxsGen, Bool.and_eq_true]
    constructor
    · by_cases lt : lo < x
      · rw [accept x lt inside, Bool.or_true]
      rw [ger_blt (le_of_not_gt lt), Bool.not_false, Bool.true_or]
    induction V with
    | nil => rfl
    | cons q V later =>
      rw [oxsScan]
      by_cases fit : x*q ≤ top
      · have two := good q (List.mem_cons_self ..)
        have tail : ∀ s ∈ V, 2 ≤ s := fun s m => good s (List.mem_cons_of_mem _ m)
        have keep : ∀ s ∈ oxsRest q V, 2 ≤ s := by
          unfold oxsRest
          split
          · exact good
          exact tail
        rw [ger_blt fit, Bool.false_or, Bool.and_eq_true]
        exact ⟨ih keep fit (pwl_fuel room two), later tail⟩
      have over : top.blt (x*q) = true := Nat.blt_eq.mpr (lt_of_not_ge fit)
      rw [over, Bool.true_or]

theorem pyt_last {callback : ℕ → ℕ → Bool}
    (good : ∀ q ∈ V, 2 ≤ q)
    (accept : ∀ y : ℕ, lo < y → y ≤ top → callback c y = true) :
    oxsAll callback lo top (c-1) V = oxsAll callback lo top c V := by
  cases c with
  | zero => rfl
  | succ c =>
    have last : (top.blt (2^(c+1)) ||
        oxsGen (callback (c+1)) lo top (Nat.log2 top+1) (2^(c+1)) V) = true := by
      rw [Bool.or_eq_true]
      by_cases inside : 2^(c+1) ≤ top
      · have nz := (Nat.two_pow_pos (c+1)).trans_le inside
        have room : top < 2^(Nat.log2 top+1) :=
          lt_of_not_ge fun le => (Nat.not_succ_le_self _) ((Nat.le_log2 nz.ne').mpr le)
        exact Or.inr (pyt_clear good inside
          (room.trans_le (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))) accept)
      exact Or.inl (Nat.blt_eq.mpr (lt_of_not_ge inside))
    simp only [oxsAll, Nat.add_sub_cancel, List.range_succ, List.all_append, List.all_cons,
      List.all_nil, last, Bool.and_true]

theorem pyt_child (C : List PnxKey) (f : ℕ) (J : List ℕ)
    (skip : pytSkip j u v lo top c = true) (low : lo < x) (high : x ≤ top) :
    orrChild (phxRun C f) j u v J (x-1) c = true := by
  have pass := pyt_tier (p := x-1) skip (by omega) (by omega)
  cases f with
  | zero => simp only [orrChild,phxRun,phxOrr,pass,Bool.true_or]
  | succ f => simp only [orrChild,phxRun,phxOrr,pass,Bool.true_or,Bool.or_true]

def pytVisit (go : OrrSearch) (j u v : ℕ) (J : List ℕ) : OrrVisit :=
  fun lo top c =>
    if pytSkip j u v lo top c && prlGuard (oxsPrimes J)
    then phxVisit go j u v J lo top (c-1)
    else phxVisit go j u v J lo top c

theorem pyt_visit (C : List PnxKey) (f j u v : ℕ) (J : List ℕ) :
    pytVisit (phxRun C f) j u v J = phxVisit (phxRun C f) j u v J := by
  funext lo top c
  rw [pytVisit]
  split
  · rename_i hit
    rw [Bool.and_eq_true] at hit
    obtain ⟨skip,guard⟩ := hit
    rw [phx_visit]
    unfold paeVisit oxsVisit
    apply pyt_last (fun q m => (prl_guard guard q m).1)
    intro y low high
    rw [pyt_child C f J skip low high,Bool.or_true]
  rfl

/-- As in Phlox53, with the maximum exponent removed only on visits
that pass the tier and prime-list checks. -/
def pytRun (C : List PnxKey) : ℕ → OrrSearch
  | 0 => phxRun C 0
  | f+1 => fun L j u v J =>
    C.contains (f+1,L,j,u,v,J) ||
      phxOrr (pytVisit (pytRun C f) j u v J) L j u v

theorem pyt_run (C : List PnxKey) (f : ℕ) : pytRun C f = phxRun C f := by
  induction f with
  | zero => rfl
  | succ f ih => simp only [pytRun,phxRun,ih,pyt_visit]

def pytTask (C : List PnxKey) : PnxKey → Bool
  | (f,L,j,u,v,J) => pytRun C f L j u v J

def pytBlock (h : ChvVector) (M : List (List ℕ)) (C : List PnxKey) (path : List Bool) : Bool :=
  pnxValue (olvWrap false h (pytRun C 6 22000)) (nmxNum false h) (nmxDen false h) (prmAt h M path)

theorem pyt_done (ready : pnxReady false C) (test : pytTask C t = true) :
    pnxDone false t = true := by
  apply prm_done ready
  obtain ⟨f,L,j,u,v,J⟩ := t
  rw [pytTask, pyt_run] at test
  exact test

theorem pyt_block (ready : pnxReady false C) (test : pytBlock h (ppvMasks false) C path = true) :
    pnxPiece false h (ppvMasks false) path = true := by
  apply prm_block ready
  rw [pytBlock,pyt_run] at test
  exact test

#print axioms pyt_clear
#print axioms pyt_last
#print axioms pyt_child
#print axioms pyt_visit
#print axioms pyt_run
#print axioms pyt_done
#print axioms pyt_block

end FiveSeedForest
