import AuriniaShell

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p r z w d k b : ℕ} {S T A : Finset ℕ}

def AurOption (b : ℕ) (A : Finset ℕ) (q : ℕ) : Prop :=
  Nat.Prime q ∧ q%3=1 ∧ q≠19 ∧ q≠79 ∧ 2^b<q+1 ∧ q+1≤2^(b+1) ∧
  ∃ i : ℕ, ∃ L : Finset ℕ, L⊆A ∧ q+1=2^i*(∏ s∈L,s)

theorem aur_reserved (C : AurContext p S T r z w d) (st : AurState T r w d b A k)
    (outside : r∉aubSmall T (b+1)) :
    ∃ j : ℕ, shiftProduct (aurShell T b)∣2^j*(∏ q∈A,q) := by
  let j := (b+1)*(aubSmall T (b+1)).card
  have hit := aub_cancel C.cand C.price C.root outside C.paid
  have cut := aur_cut C st 1 j (by rw [one_mul];exact hit)
  rw [one_mul] at cut
  exact ⟨j+d,cut⟩

theorem aur_option (C : AurContext p S T r z w d) (st : AurState T r w d b A k)
    (outside : r∉aubSmall T (b+1)) {q : ℕ} (qm : q∈aurShell T b) :
    q∈T ∧ AurOption b A q := by
  obtain ⟨qt,lo,hi⟩ := aur_shell_mem.mp qm
  obtain ⟨_,qp,res,out⟩ := aub_spec C.cand qt
  have ban : q≠19 ∧ q≠79 := by
    rcases (asc_mem.mp C.cand).2.1 with h|h <;> rw [h] at out <;>
      simp only [mem_insert,mem_singleton] at out <;> omega
  obtain ⟨j,dv⟩ := aur_reserved C st outside
  have sd : q+1∣shiftProduct (aurShell T b) := dvd_prod_of_mem (fun i : ℕ => i+1) qm
  exact ⟨qt,qp,res,ban.1,ban.2,by omega,by omega,
    aur_extract st.spec (Nat.succ_pos q) (sd.trans dv)⟩

theorem aur_advance (C : AurContext p S T r z w d) (st : AurState T r w d b A k)
    (outside : r∉aubSmall T (b+1)) {J : Finset ℕ} {a : ℕ} (sub : J⊆A)
    (price : shiftProduct (aurShell T b)=2^a*(∏ q∈J,q)) :
    AurState T r w d (b+1) ((A\J)∪aurShell T b) (k+a) := by
  let X := aurShell T b
  let D := aubSmall T b
  have dis : Disjoint (A\J) X := by
    apply disjoint_left.mpr
    intro q m h
    exact aur_out C st (aur_shell_mem.mp h).1 (mem_sdiff.mp h).2 (mem_sdiff.mp m).1
  refine ⟨outside,?_,?_⟩
  · intro q h
    rcases mem_union.mp h with qm|qm
    · exact st.spec q (mem_sdiff.mp qm).1
    obtain ⟨lo,qp,_⟩ := aub_spec C.cand (aur_shell_mem.mp qm).1
    exact ⟨qp,by omega⟩
  · have split : shiftProduct (aubSmall T (b+1))=shiftProduct X*shiftProduct D :=
      (prod_sdiff (f:=fun q : ℕ => q+1) (aur_nested T b)).symm
    have whole : (∏ q∈aubSmall T (b+1),q)=(∏ q∈X,q)*(∏ q∈D,q) :=
      (prod_sdiff (aur_nested T b)).symm
    have eq : 2^k*w*(∏ q∈D,q)=2^d*(∏ q∈A,q)*shiftProduct D := st.eq
    have cost : shiftProduct X=2^a*(∏ q∈J,q) := price
    change 2^(k+a)*w*(∏ q∈aubSmall T (b+1),q)=
      2^d*(∏ q∈(A\J)∪X,q)*shiftProduct (aubSmall T (b+1))
    rw [whole,split,cost,prod_union dis,pow_add]
    calc
      _ = (2^a*(∏ q∈X,q))*(2^k*w*(∏ q∈D,q)) := by ring
      _ = _ := by rw [eq,←prod_sdiff sub];ring

#print axioms aur_reserved
#print axioms aur_option
#print axioms aur_advance

end FiveSeedForest
