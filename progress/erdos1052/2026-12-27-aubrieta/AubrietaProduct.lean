import AubrietaBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {p q : ℕ} {S T : Finset ℕ}

theorem aub_paid_size (m : T∈ascCandidates S p) (qm : q∈T) (paid : 0<oddCost S {q}) :
    22≤q+1 := by
  have hit : ∃ s∈S,s∣q+1 := by
    by_contra! bad
    apply paid.ne'
    unfold oddCost
    exact sum_eq_zero (fun s sm => by
      rw [singleton_charge,Nat.factorization_eq_zero_of_not_dvd (bad s sm)])
  obtain ⟨s,sm,sd⟩ := hit
  have low : 11≤s := by
    rcases (asc_mem.mp m).2.1 with h|h <;> rw [h] at sm <;>
      simp only [mem_insert,mem_singleton] at sm <;> omega
  have sp := asc_base (asc_mem.mp m).2.1 (mem_insert_of_mem sm)
  obtain ⟨qb,qp,_⟩ := aub_spec m qm
  have both := (Nat.coprime_two_left.mpr (sp.odd_of_ne_two (by omega))).mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp (qp.odd_of_ne_two (by omega)).add_one) sd
  have := Nat.le_of_dvd (Nat.succ_pos q) both
  omega

theorem aub_bare_product (m : T∈ascCandidates S p) :
    (2/3:ℚ)≤∏ q∈aubBare S T T,aubY q := by
  have floor : ∀ q∈T,2^1≤q := fun _ h => by have := (aub_spec m h).1;omega
  have portion := aub_bare m (Finset.Subset.refl T) (by decide : Odd (1:ℕ)) floor
  have sub : aubBare S T T⊆T := (filter_subset _ _).trans (filter_subset _ _)
  apply le_trans _ (aub_deficit m sub)
  norm_num1 at portion
  linarith

theorem aub_paid_product (m : T∈ascCandidates S p) :
    (10/11:ℚ)^oddCost S T≤∏ q∈arn_terminals T \ aubBare S T T,aubY q := by
  let A := arn_terminals T \ aubBare S T T
  have sub : A⊆T := sdiff_subset.trans (filter_subset _ _)
  have paid : ∀ q∈A,0<oddCost S {q} := by
    intro q h
    obtain ⟨term,out⟩ := mem_sdiff.mp h
    exact Nat.pos_of_ne_zero (fun eq => out (mem_filter.mpr ⟨term,eq,(mem_filter.mp term).2⟩))
  have count := aub_paid_count S sub paid
  calc
    (10/11:ℚ)^oddCost S T ≤ (10/11:ℚ)^A.card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) count
    _ = ∏ _q∈A,(10/11:ℚ) := (prod_const _).symm
    _ ≤ ∏ q∈A,aubY q := by
      apply prod_le_prod (fun _ _ => by norm_num)
      intro q h
      have size : (22:ℚ)≤q+1 := by exact_mod_cast aub_paid_size m (sub h) (paid _ h)
      unfold aubY
      rw [le_div_iff₀ (by positivity)]
      linarith

theorem aub_product (m : T∈ascCandidates S p) :
    (2/3:ℚ)*(10/11)^oddCost S T≤arnRatio T := by
  have sub : aubBare S T T⊆arn_terminals T := filter_subset _ _
  have h := mul_le_mul (aub_bare_product m) (aub_paid_product m)
    (by positivity) ((by norm_num : (0:ℚ)≤2/3).trans (aub_bare_product m))
  rw [mul_comm (∏ q∈aubBare S T T,aubY q),prod_sdiff sub] at h
  exact h.trans (aub_weight m (Finset.Subset.refl T))

#print axioms aub_paid_size
#print axioms aub_bare_product
#print axioms aub_paid_product
#print axioms aub_product

end FiveSeedForest
