import AubrietaLeaves

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {p b : ℕ} {S T D W A B : Finset ℕ}

theorem aub_paid_count (S : Finset ℕ) (sub : B⊆W) (paid : ∀ q∈B,0<oddCost S {q}) :
    B.card≤oddCost S W := by
  apply le_trans _ (arn_cost_mono S sub)
  rw [cost_by_vertex,card_eq_sum_ones]
  exact sum_le_sum paid

theorem aub_inject (m : T∈ascCandidates S p) (sub : D⊆T)
    (inc : A⊆arn_terminals (T \ D)) (zero : ∀ q∈A,oddCost S {q}=0)
    (out : ∀ q∈A,q∉aubBare S T (T \ D)) : A.card≤(astHeads D).card := by
  have reach : ∀ q∈A,∃ r∈astHeads D,r∣q+1 := by
    intro q h
    obtain ⟨qm,no⟩ := mem_filter.mp (inc h)
    obtain ⟨qt,qd⟩ := mem_sdiff.mp qm
    have hit : ∃ r∈T,r∣q+1 := by
      by_contra! miss
      exact out q h (mem_filter.mpr ⟨inc h,zero q h,miss⟩)
    obtain ⟨r,rm,rd⟩ := hit
    have own : r∈D := Classical.byContradiction (fun absent => no r (mem_sdiff.mpr ⟨rm,absent⟩) rd)
    exact ⟨r,mem_filter.mpr ⟨own,aub_unused m sub qt qd rm rd⟩,rd⟩
  let child (q : ℕ) := if h : q∈A then (reach q h).choose else 0
  have spec (q : ℕ) (h : q∈A) : child q∈astHeads D ∧ child q∣q+1 := by
    simpa only [child,dif_pos h] using (reach q h).choose_spec
  have inside : A⊆T := fun _ h => (mem_sdiff.mp (mem_filter.mp (inc h)).1).1
  apply card_le_card_of_injOn child
  · exact fun _ h => (spec _ h).1
  intro q qm r rm eq
  have a := spec q qm
  have c := spec r rm
  rw [←eq] at c
  exact aub_unique m (inside qm) (inside rm) (sub (mem_filter.mp a.1).1) a.2 c.2

theorem aub_count (m : T∈ascCandidates S p) (sub : D⊆T) :
    (arn_terminals (T \ D) \ aubBare S T (T \ D)).card≤
      (astHeads D).card+(oddCost S T-oddCost S D) := by
  let W := T \ D
  let B := arn_terminals W \ aubBare S T W
  let A := B.filter fun q => oddCost S {q}=0
  have ab : A⊆B := filter_subset _ _
  have bl : B⊆arn_terminals W := sdiff_subset
  have bw : B⊆W := bl.trans (filter_subset _ _)
  have inj := aub_inject m sub (ab.trans bl) (fun _ h => (mem_filter.mp h).2)
    (fun _ h => (mem_sdiff.mp (ab h)).2)
  have paid : ∀ q∈B \ A,0<oddCost S {q} := by
    intro q h
    obtain ⟨qm,abs⟩ := mem_sdiff.mp h
    exact Nat.pos_of_ne_zero (fun eq => abs (mem_filter.mpr ⟨qm,eq⟩))
  have cap := aub_paid_count S ((sdiff_subset : B \ A⊆B).trans bw) paid
  have cost : oddCost S W+oddCost S D=oddCost S T := by
    rw [cost_by_vertex S W,cost_by_vertex S D,cost_by_vertex S T]
    exact sum_sdiff sub
  have size := card_sdiff_add_card_eq_card ab
  change B.card≤_
  omega

theorem aub_tail (m : T∈ascCandidates S p) (sub : D⊆T)
    (odd : Odd b) (floor : ∀ q∈T \ D,2^b≤q) :
    1-aubLoss S T D b≤arnRatio (T \ D) := by
  let W := T \ D
  let L := arn_terminals W
  let A := aubBare S T W
  have inc : A⊆L := filter_subset _ _
  have lw : L⊆W := filter_subset _ _
  have wt : W⊆T := sdiff_subset
  have first : (∑ q∈A,(1:ℚ)/(q+1))≤1/(3*(2:ℚ)^b) := aub_bare m wt odd floor
  have second : (∑ q∈L \ A,(1:ℚ)/(q+1))≤
      (((astHeads D).card+(oddCost S T-oddCost S D) : ℕ):ℚ)/(2^b+1) := by
    have h : (∑ q∈L \ A,(1:ℚ)/(q+1))≤∑ _q∈L \ A,(1:ℚ)/(2^b+1) := by
      apply sum_le_sum
      intro q qm
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right (floor q (lw (mem_sdiff.mp qm).1)) 1
    rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one] at h
    apply h.trans
    exact div_le_div_of_nonneg_right (by exact_mod_cast aub_count m sub) (by positivity)
  have split : (∑ q∈L \ A,(1:ℚ)/(q+1))+(∑ q∈A,(1:ℚ)/(q+1))=∑ q∈L,(1:ℚ)/(q+1) :=
    sum_sdiff inc
  apply le_trans _ ((aub_deficit m (lw.trans wt)).trans (aub_weight m wt))
  unfold aubLoss
  linarith only [first,second,split]

#print axioms aub_paid_count
#print axioms aub_inject
#print axioms aub_count
#print axioms aub_tail

end FiveSeedForest
