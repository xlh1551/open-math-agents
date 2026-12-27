import AstrantiaLow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {a q k : ℕ} {U E : Finset ℕ}

theorem ast_frontier (free : AstFree U) (sub : E⊆U)
    (heads : astHeads E={a,127}) (m : q∈astCross U (U \ E)) :
    ∃ s∈U,s∣q+1 ∧ (s=a ∨ s=127) := by
  obtain ⟨s,sm,hit⟩ := (ast_cross m).2.2
  have h : s∈astHeads E := mem_filter.mpr (ast_head free sub m sm hit)
  rw [heads,mem_insert,mem_singleton] at h
  exact ⟨s,sm,hit,h⟩

theorem ast_pair (free : AstFree U) (sub : E⊆U)
    (low : ∀ q∈U \ E,512≤q) (skip : ∀ q∈U \ E,q≠1663)
    (heads : astHeads E={a,127}) (which : a=13 ∨ a=1663)
    (m : q∈astCross U (U \ E)) : 32768≤q ∨ (a∣q+1 ∧ 127∣q+1 ∧ 2*a*127≤q+1) := by
  obtain ⟨s,sm,hit,_⟩ := ast_frontier free sub heads m
  have rest := (ast_cross m).1
  apply ast_both free (mem_sdiff.mp rest).1 (low _ rest) (skip _ rest) sm hit which
  intro r rm dv
  have h : r∈astHeads E := mem_filter.mpr (ast_head free sub m rm dv)
  rwa [heads,mem_insert,mem_singleton] at h

-- Split the two possible small children in order to use a separate
-- lower bound on the size of each parent.
theorem ast_sharp (free : AstFree U) (sub : E⊆U)
    (low : ∀ q∈U \ E,512≤q) (skip : ∀ q∈U \ E,q≠1663)
    (heads : astHeads E={a,127}) (which : a=13 ∨ a=1663)
    (kp : 0<k) (large : k<32768) (bound : k+2≤2*a*127) :
    1-2*((1/(k:ℚ)+1/32767)+8/(21*2048))≤arnRatio (U \ E) := by
  let B := astCross U (U \ E)
  let L := B.filter (fun q => a∣q+1)
  have first : L⊆B := filter_subset _ _
  have inc : B⊆U := fun _ m => (mem_sdiff.mp (ast_cross m).1).1
  have cut1 : ∀ q∈L,k<q := by
    intro q m
    rcases ast_pair free sub low skip heads which (first m) with h|⟨_,_,h⟩ <;> omega
  have cover1 : ∀ q∈L,∃ s∈({a} : Finset ℕ),s∈U ∧ s∣q+1 := by
    intro q m
    have am : a∈astHeads E := by rw [heads];exact mem_insert_self _ _
    exact ⟨a,mem_singleton_self a,sub (mem_filter.mp am).1,(mem_filter.mp m).2⟩
  have cut2 : ∀ q∈B \ L,32767<q := by
    intro q m
    obtain ⟨qm,out⟩ := mem_sdiff.mp m
    rcases ast_pair free sub low skip heads which qm with h|⟨h,_,_⟩
    · exact h
    exact (out (mem_filter.mpr ⟨qm,h⟩)).elim
  have cover2 : ∀ q∈B \ L,∃ s∈({127} : Finset ℕ),s∈U ∧ s∣q+1 := by
    intro q m
    obtain ⟨qm,out⟩ := mem_sdiff.mp m
    obtain ⟨s,sm,dv,alt⟩ := ast_frontier free sub heads qm
    rcases alt with ha|h
    · rw [ha] at dv
      exact (out (mem_filter.mpr ⟨qm,dv⟩)).elim
    exact ⟨s,mem_singleton.mpr h,sm,dv⟩
  have one := ast_loss free (first.trans inc) kp cut1 cover1
  have two := ast_loss free ((sdiff_subset : B \ L⊆B).trans inc) (by decide : 0<32767) cut2 cover2
  simp only [card_singleton,Nat.cast_one] at one two
  have total : (∑ q∈B,arn_weight q)≤1/(k:ℚ)+1/32767 := by
    have split : (∑ q∈B \ L,arn_weight q)+(∑ q∈L,arn_weight q)=∑ q∈B,arn_weight q := sum_sdiff first
    norm_num1 at two
    linarith only [one,two,split]
  have h := ast_tail free (sdiff_subset : U \ E⊆U) (by decide : 3≤11) ⟨5,rfl⟩
    (ast_pure_high free low) total
  norm_num1 at h ⊢
  exact h

#print axioms ast_frontier
#print axioms ast_pair
#print axioms ast_sharp

end FiveSeedForest
