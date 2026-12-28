import Phlox53Search

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {n : ℕ} {S O : Finset ℕ} {A : List ℕ} {path : List Bool}
    {node : Option PnxNode}

/-- A fixed outside set and one compatible mask realize this prefix.
Only the prefix table and the actual running fraction enter the test. -/
def phxNode (O : Finset ℕ) (A : List ℕ) : Option PnxNode → Prop
  | none => False
  | some (R,zs,e,x,y,J,M) =>
    nmxTable 22000 R zs = true ∧ A ∈ M ∧
    ∃ r : ℚ, gerRep x y r ∧ nerPossible false (ppvVector false) 22000 O A R e r J.toFinset

def phxPoint (path : List Bool) := pnxAt false (ppvVector false) (ppvMasks false) path

def phxLive (O : Finset ℕ) (A : List ℕ) (path : List Bool) := phxNode O A (phxPoint path)

def phxFree : Option PnxNode → List ℕ
  | none => []
  | some (_,_,_,_,_,J,_) => J

def phxPiece (path : List Bool) : Bool :=
  pnxPiece false (ppvVector false) (ppvMasks false) path

theorem phx_free (ok : phxNode O A node) : (phxFree node).toFinset ⊆ O := by
  cases node with
  | none => exact (show False from ok).elim
  | some s =>
    obtain ⟨R,zs,e,x,y,J,M⟩ := s
    rw [phxNode] at ok
    obtain ⟨_,_,_,_,_,_,X,Y,used,_,_,free,_,_⟩ := ok
    have sub : Y ∪ X ⊆ O := by rw [used]; exact filter_subset _ _
    exact free.1.trans (subset_union_left.trans sub)

theorem phx_split (ok : phxNode O A node) :
    phxNode O A (pnxStep (nmxNum false (ppvVector false)) (nmxDen false (ppvVector false))
      false node) ∨
    phxNode O A (pnxStep (nmxNum false (ppvVector false)) (nmxDen false (ppvVector false))
      true node) := by
  cases node with
  | none => exact (show False from ok).elim
  | some s =>
    obtain ⟨R,zs,e,x,y,J,M⟩ := s
    cases R with
    | nil => exact Or.inl ok
    | cons row R =>
      obtain ⟨p,c,C⟩ := row
      rw [phxNode] at ok
      obtain ⟨table,pick,r,price,feasible⟩ := ok
      have cut := nmx_complete table feasible price
      have tail := nmx_tail table
      rcases ner_split feasible with skip|⟨le,miss,kids,take⟩
      · left
        simp only [pnxStep, cut, Bool.false_eq_true, if_false]
        exact ⟨tail,pick,r,price,skip⟩
      right
      have keep := ngl_masks pick miss
      have cont := ngl_stop le keep kids
      rw [←ngl_free] at take
      simp only [pnxStep, cut, cont, Bool.false_eq_true, if_false, if_true]
      exact ⟨tail,keep,_,nmx_update price p,take⟩

theorem phx_next (ok : phxLive O A path) :
    phxLive O A (false::path) ∨ phxLive O A (true::path) :=
  phx_split (node := phxPoint path) ok

theorem phx_reached {finish : NglFinish} (ok : phxNode O A node)
    (test : pnxValue finish (nmxNum false (ppvVector false)) (nmxDen false (ppvVector false))
      node = true) :
    nglReached finish false (ppvVector false) 22000 O := by
  cases node with
  | none => exact (show False from ok).elim
  | some s =>
    obtain ⟨R,zs,e,x,y,J,M⟩ := s
    rw [phxNode] at ok
    obtain ⟨table,pick,r,price,feasible⟩ := ok
    exact ngl_sound table feasible price pick test

/-- One and the same mask works for every partial path. A verified
piece rules out a live state even when the prefix is incomplete. -/
theorem phx_start (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    ∃ A ∈ ppvMasks false, Disjoint A.toFinset O ∧ phxLive O A [] ∧
      ∀ path, phxLive O A path → phxPiece path ≠ true := by
  intro O
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha
  have vector : chvVector (sourceForest n S 2) 53 = ppvVector false :=
    (pst_complete D large shape cost).2.1
  obtain ⟨M,hit,A,pick,table,ok,_⟩ := nmx_root D large shape cost ha
  have masks : M = ppvMasks false := ppv_unique false (_,M) hit vector
  subst M
  rw [vector] at ok
  have start : phxLive O A [] := by
    unfold phxLive phxPoint
    rw [pnxAt, phxNode]
    refine ⟨table,pick,1,by norm_num [gerRep],?_⟩
    exact ok
  refine ⟨A,pick,ok.1.dis,start,?_⟩
  intro P live test
  let finish := paeRun false pnxFermat 6 22000
  have reach := phx_reached (node := phxPoint P) (finish := olvWrap false (ppvVector false) finish)
    (O := O) (A := A) live test
  rw [←vector] at reach
  exact pae_reject D large shape cost ha pnx_pass 6
    (olv_reached D large shape ha hb finish reach)

#print axioms phx_free
#print axioms phx_split
#print axioms phx_next
#print axioms phx_reached
#print axioms phx_start

end FiveSeedForest
