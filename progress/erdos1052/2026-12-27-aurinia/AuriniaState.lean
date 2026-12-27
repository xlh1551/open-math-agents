import AuriniaBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

-- Reserve the occurrence z in the successor of the required root r.
structure AurContext (p : ℕ) (S T : Finset ℕ) (r z w d : ℕ) : Prop where
  cand : T∈ascCandidates S p
  cost : oddCost S T=2
  root : r∈T
  hit : r∣arnU p
  mod8 : r%8=3
  zm : z∈S
  res : z%3=2
  paid : z∣r+1
  wm : w∈S
  price : aubOdd S T=z*w
  split : d+charge T 2=p

-- For a cutoff 2^b, A carries the unused small children and any
-- unspent w. Only (z,A,k) will be needed in a finite row.
structure AurState (T : Finset ℕ) (r w d b : ℕ) (A : Finset ℕ) (k : ℕ) : Prop where
  outside : r∉aubSmall T b
  spec : ∀ q∈A,q.Prime ∧ q≠2
  eq : let D := aubSmall T b
       2^k*w*(∏ q∈D,q)=2^d*(∏ q∈A,q)*shiftProduct D

def AurKeep (b z : ℕ) (A : Finset ℕ) (k : ℕ) : Prop :=
  let N := 3*z*(∏ q∈A,q)
  let B := (2:ℕ)^b
  let den := 3*B*(B+1)
  2^k<N ∧ (3≤b → b%2=1 →
    2^31*N*den ≤ 2^k*(2^31+1)*den+2^31*N*2*(3*B*(A.card+1)+(B+1)))

instance aurDecide (b z : ℕ) (A : Finset ℕ) (k : ℕ) : Decidable (AurKeep b z A k) := by
  unfold AurKeep
  dsimp only
  infer_instance

variable {p r z w d k b : ℕ} {S T A : Finset ℕ}

theorem aur_member (C : AurContext p S T r z w d) {q : ℕ} (qm : q∈S) :
    q.Prime ∧ q≠2 := by
  have shape := (asc_mem.mp C.cand).2.1
  refine ⟨asc_base shape (mem_insert_of_mem qm),?_⟩
  rcases shape with h|h <;> rw [h] at qm <;> simp only [mem_insert,mem_singleton] at qm <;> omega

theorem aur_start (C : AurContext p S T r z w d) : AurState T r w d 1 {w} d := by
  have first : aubSmall T 1=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q h
    obtain ⟨qm,lt⟩ := mem_filter.mp h
    have := (aub_spec C.cand qm).1
    omega
  constructor
  · rw [first]
    exact notMem_empty _
  · intro q m
    rw [mem_singleton.mp m]
    exact aur_member C C.wm
  · intro D
    have empty : D=∅ := first
    have h : shiftProduct ∅=1 := prod_empty
    rw [empty,prod_singleton,prod_empty,h]

theorem aur_initial (m : T∈ascCandidates S p) (cost : oddCost S T=2) :
    ∃ r z w d : ℕ,AurContext p S T r z w d ∧ AurState T r w d 1 {w} d ∧
      2^d<3*(z*w) ∧ 3*(z*w)<2^(d+1) ∧ 200*(3*(z*w))*2^31≤363*2^d*(2^31+1) := by
  obtain ⟨r,rm,rd,hr,z,zm,hz,zd,w,wm,price,d,split,lo,hi,slack⟩ := aur_price m cost
  have C : AurContext p S T r z w d :=
    ⟨m,cost,rm,rd,hr,zm,hz,zd,wm,price,split⟩
  exact ⟨r,z,w,d,C,aur_start C,lo,hi,slack⟩

#print axioms aur_member
#print axioms aur_start
#print axioms aur_initial

end FiveSeedForest
