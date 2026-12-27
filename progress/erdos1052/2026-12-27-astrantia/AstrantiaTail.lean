import AstrantiaWeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {q s k b : ℕ} {U W D B H : Finset ℕ}

noncomputable def astPure (U W : Finset ℕ) :=
  (arn_terminals W).filter fun q => ∀ s∈U,¬s∣q+1

noncomputable def astCross (U W : Finset ℕ) := arn_terminals W \ astPure U W

theorem ast_cross (m : q∈astCross U W) :
    q∈W ∧ (∀ s∈W,¬s∣q+1) ∧ ∃ s∈U,s∣q+1 := by
  obtain ⟨terminal,no⟩ := mem_sdiff.mp m
  obtain ⟨qm,cut⟩ := mem_filter.mp terminal
  refine ⟨qm,cut,?_⟩
  by_contra! bad
  exact no (mem_filter.mpr ⟨terminal,bad⟩)

theorem ast_head (free : AstFree U) (sub : D⊆U) (m : q∈astCross U (U \ D))
    (sm : s∈U) (dv : s∣q+1) : s∈D ∧ ¬s∣shiftProduct D := by
  obtain ⟨qm,no,_⟩ := ast_cross m
  obtain ⟨qu,qd⟩ := mem_sdiff.mp qm
  exact ⟨Classical.byContradiction fun h => no s (mem_sdiff.mpr ⟨sm,h⟩) dv,
    ast_no_parent free sub qu qd sm dv⟩

theorem ast_inject (free : AstFree U) (sub : B⊆U)
    (cover : ∀ q∈B,∃ s∈H,s∈U ∧ s∣q+1) : B.card≤H.card := by
  let child (q : ℕ) := if m : q∈B then (cover q m).choose else 0
  have spec (q : ℕ) (m : q∈B) : child q∈H ∧ child q∈U ∧ child q∣q+1 := by
    simpa only [child,dif_pos m] using (cover q m).choose_spec
  apply card_le_card_of_injOn child
  · exact fun _ m => (spec _ m).1
  intro q qm r rm eq
  have a := spec q qm
  have c := spec r rm
  rw [←eq] at c
  exact ast_unique free (sub qm) (sub rm) a.2.1 a.2.2 c.2.2

theorem ast_loss (free : AstFree U) (sub : B⊆U) (kp : 0<k)
    (floor : ∀ q∈B,k<q) (cover : ∀ q∈B,∃ s∈H,s∈U ∧ s∣q+1) :
    (∑ q∈B,arn_weight q)≤(H.card:ℚ)/k := by
  have bound : (∑ q∈B,arn_weight q)≤∑ _q∈B,(1:ℚ)/k := by
    apply sum_le_sum
    intro q m
    have lt : (k:ℚ)+1≤q := by exact_mod_cast floor q m
    have pos : (0:ℚ)<k := by exact_mod_cast kp
    unfold arn_weight
    exact one_div_le_one_div_of_le pos (by linarith)
  have le : (B.card:ℚ)≤H.card := by exact_mod_cast ast_inject free sub cover
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one] at bound
  exact bound.trans (div_le_div_of_nonneg_right le (by positivity))

theorem ast_tail (free : AstFree U) (sub : W⊆U) (big : 3≤b) (odd : Odd b)
    (floor : ∀ q∈astPure U W,2^b≤q) {loss : ℚ}
    (cut : (∑ q∈astCross U W,arn_weight q)≤loss) :
    1-2*(loss+8/(21*(2:ℚ)^b))≤arnRatio W := by
  have forms : ∀ q∈astPure U W,∃ a : ℕ,b<a ∧ Odd a ∧ q+1=2^a := by
    intro q m
    obtain ⟨terminal,no⟩ := mem_filter.mp m
    obtain ⟨a,_,oa,eq⟩ := ast_terminal free sub terminal (fun s sm dv => (no s sm dv).elim)
    have := floor q m
    exact ⟨a,(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega),oa,eq⟩
  have sum := arn_odd_leaf_series big odd forms
  have pure : (∑ q∈astPure U W,arn_weight q)≤8/(21*(2:ℚ)^b) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact sum
  have eq : (∑ q∈astCross U W,arn_weight q)+(∑ q∈astPure U W,arn_weight q)=
      ∑ q∈arn_terminals W,arn_weight q := sum_sdiff (filter_subset _ _)
  have defic := ast_deficit free sub
  linarith only [defic,eq,pure,cut]

#print axioms ast_cross
#print axioms ast_head
#print axioms ast_inject
#print axioms ast_loss
#print axioms ast_tail

end FiveSeedForest
