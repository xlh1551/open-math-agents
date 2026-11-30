import FivePrice361LargeMersenneTail

namespace FiveSeedForest
open Finset
set_option maxHeartbeats 2400000

/-- Above 2²⁹, the only possible Mersenne terminal before the
geometric tail above exponent 59 is 2³¹-1. -/
theorem mersenne_weight_above_29 {L : Finset ℕ}
    (props : ∀r∈L,r.Prime ∧ ∃e : ℕ,29<e ∧ Odd e ∧ r+1=2^e) :
    (∑r∈L,weight r)≤1/2147483646+8/(21*(2:ℚ)^59) := by
  classical
  let E:=L.erase 2147483647
  have forms (r : ℕ) (rm : r∈E) : r.Prime ∧ ∃e : ℕ,31<e ∧ Odd e ∧ r+1=2^e := by
    obtain ⟨prime,e,lo,odd,form⟩ := props r (mem_of_mem_erase rm)
    refine ⟨prime,e,?_,odd,form⟩
    by_contra! hi
    have eq : e=31 := by
      have rem := Nat.odd_iff.mp odd
      omega
    rw [eq] at form
    norm_num at form
    exact (mem_erase.mp rm).1 (by omega)
  have tail := mersenne_weight_above_31 forms
  have sub : L⊆insert 2147483647 E := by
    intro r rm
    by_cases eq : r=2147483647
    · exact mem_insert.mpr (Or.inl eq)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨eq,rm⟩)
  have mass : (∑r∈L,weight r)≤∑r∈insert 2147483647 E,weight r := by
    apply sum_le_sum_of_subset_of_nonneg sub
    intro r rm _
    rcases mem_insert.mp rm with rfl|hit
    · norm_num [weight]
    · have rp := (props r (mem_of_mem_erase hit)).1
      exact one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast rp.one_le))
  rw [sum_insert (show 2147483647∉E from fun h => (mem_erase.mp h).1 rfl)] at mass
  rw [show weight 2147483647=1/2147483646 by norm_num [weight]] at mass
  linarith

end FiveSeedForest

#print axioms FiveSeedForest.mersenne_weight_above_29
