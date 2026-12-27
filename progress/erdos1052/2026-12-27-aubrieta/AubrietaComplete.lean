import AubrietaPair

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p b j C : ℕ} {S T : Finset ℕ}

theorem aub_two (m : T∈ascCandidates S p) (cost : oddCost S T=2) :
    ∃ z∈S,z%3=2 ∧ ∃ w∈S,∃ d : ℕ,8≤d ∧ d≤13 ∧
      d+charge T 2=p ∧ aubOdd S T=z*w ∧
      ∀ b : ℕ,3≤b → Odd b →
        AubWindow S (aubSmall T b) 2 (z*w) d b ∧
        (2^b≤6*p → AubResidual S (aubSmall T b) w b) := by
  obtain ⟨z,zm,res,w,wm,eq,paid⟩ := aub_paid m cost
  have shape := (asc_mem.mp m).2.1
  have zh : z≤53 ∧ w≤79 := by
    rcases shape with h|h <;> rw [h] at zm wm <;>
      simp only [mem_insert,mem_singleton] at zm wm <;> omega
  obtain ⟨lo,_⟩ := aub_exponents m
  let d := p-charge T 2
  have split : d+charge T 2=p := by unfold d;omega
  obtain ⟨lower,upper,_⟩ := aub_scale m d split
  rw [cost] at lower
  rw [eq] at upper
  have dl : 8≤d := by
    by_contra! h
    have := lower.trans (Nat.pow_le_pow_right (by decide) (show d≤7 by omega))
    exact (by decide : ¬2*10^2≤2^7) this
  have dh : d≤13 := by
    by_contra! h
    have bound := Nat.mul_le_mul_left 3 (Nat.mul_le_mul zh.1 zh.2)
    have := (Nat.pow_le_pow_right (by decide : 0<2) (show 14≤d by omega)).trans_lt
      (upper.trans_le bound)
    exact (by decide : ¬2^14<3*(53*79)) this
  refine ⟨z,zm,res,w,wm,d,dl,dh,split,eq,fun b big odd => ⟨?_,paid b⟩⟩
  rw [←eq,←cost]
  exact aub_window m big odd

theorem aub_complete (D : Data n S) (large : 17≤padicValNat 2 n)
    (cheap : oddCost S (sourceForest n S 2)≤2) :
    let e := padicValNat 2 n
    e.Prime ∧ 31≤e ∧ ∃ z∈S,z%3=2 ∧ ∃ w∈S,∃ d : ℕ,8≤d ∧ d≤13 ∧
      ∃ T∈ascCandidates S e,oddCost S T=2 ∧ d+charge T 2=e ∧ aubOdd S T=z*w ∧
      ∀ b : ℕ,3≤b → Odd b →
        AubWindow S (aubSmall T b) 2 (z*w) d b ∧
        (2^b≤6*e → AubResidual S (aubSmall T b) w b) := by
  intro e
  obtain ⟨_,pp,_,T,m,cost⟩ := ast_two D large cheap
  obtain ⟨z,zm,res,w,wm,d,dl,dh,split,eq,tests⟩ := aub_two m cost
  exact ⟨pp,ast_index m,z,zm,res,w,wm,d,dl,dh,T,m,cost,split,eq,tests⟩

#print axioms aub_two
#print axioms aub_complete

end FiveSeedForest
