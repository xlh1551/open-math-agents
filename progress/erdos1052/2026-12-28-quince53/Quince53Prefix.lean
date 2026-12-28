import Pyrethrum53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {n L : ℕ} {S O W Y : Finset ℕ} {A : List ℕ} {node : Option PnxNode}

def qncLate (L : ℕ) : Option PnxNode → Bool
  | none => false
  | some (R,_,_,_,_,_,_) => R.all fun row => Nat.blt (L-1) row.1

/-- Once the remaining rows are all late, the genuine small-prime
prefix is contained in the set accounting for the running price. -/
theorem qnc_paid (lim : L ≤ 22000) (ok : phxNode O A node) (late : qncLate L node = true) :
    ∃ Y : Finset ℕ, nrxPrefix O L ⊆ Y ∧ phxRatio node = arnRatio Y := by
  cases node with
  | none => exact (show False from ok).elim
  | some s =>
    obtain ⟨R,zs,e,x,y,J,M⟩ := s
    rw [phxNode] at ok
    rw [qncLate] at late
    obtain ⟨_,_,r,price,_,_,X,Y,used,_,pend,_,_,ratio⟩ := ok
    refine ⟨Y, ?_, price.2.trans ratio⟩
    intro p pm
    obtain ⟨po,lt⟩ := mem_filter.mp pm
    have hit : p ∈ nrxPrefix O 22000 := mem_filter.mpr ⟨po, by omega⟩
    rw [←used] at hit
    rcases mem_union.mp hit with yes|later
    · exact yes
    obtain ⟨C,member,_⟩ := pend p later
    have over : L-1 < p := Nat.blt_eq.mp (List.all_eq_true.mp late _ member)
    omega

/-- A small vertex must be in the final free list or a child of one
of its entries. The check is used only for these particular prefixes. -/
abbrev qncRecord (L : ℕ) (node : Option PnxNode) (W : Finset ℕ) : Prop :=
  qncLate L node = true ∧ phxRatio node = arnRatio W ∧ 0 < arnRatio W ∧
  ∀ q ∈ W, q < L ∧ (q ∈ phxFree node ∨ (q.Prime ∧ q ≠ 2 ∧ q ∉ crlLabels 53 ∧
    ∃ p ∈ phxFree node, q ∣ p+1))

theorem qnc_exact (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (lim : L ≤ 22000) (ok : phxNode (kdnOutside n S false) A node) (recorded : qncRecord L node W) :
    nrxPrefix (kdnOutside n S false) L = W := by
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [pst_low D large shape cost]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 12 ≤ 22)) ha
  obtain ⟨late,eq,pos,kids⟩ := recorded
  have free := phx_free ok
  have sub : W ⊆ nrxPrefix (kdnOutside n S false) L := by
    intro q qm
    obtain ⟨lt,known⟩ := kids q qm
    refine mem_filter.mpr ⟨?_,lt⟩
    rcases known with direct|⟨pr,ne,out,p,mem,dv⟩
    · exact free (List.mem_toFinset.mpr direct)
    rw [←shape] at out
    exact (lvd_child D ha hb (free (List.mem_toFinset.mpr mem)) pr ne out dv).1
  obtain ⟨Y,inc,price⟩ := qnc_paid lim ok late
  have back := phx_unique (sub.trans inc) pos (price.symm.trans eq)
  exact Subset.antisymm (inc.trans back) sub

#print axioms qnc_paid
#print axioms qnc_exact

end FiveSeedForest
