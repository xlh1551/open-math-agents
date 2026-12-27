import ConeflowerOutside

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ} {a : Bool}

def cnfD (a : Bool) : ℕ := if a then 15 else 9

theorem cnf_shift (D : Data n S) (a : Bool) :
    2^(∑ q ∈ cnfW n S a, branchCost q) ∣ ∏ q ∈ cnfW n S a, (crdPower n q+1) := by
  rw [←prod_pow_eq_pow_sum]
  apply prod_dvd_prod_of_dvd
  intro q qm
  obtain ⟨po, out, _⟩ := cnf_mem qm
  rw [(crl_plain D po out).1]
  exact (padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).mpr le_rfl

-- When 11 is exceptional, its power consumes at least one dyadic place.
-- The shifts at 31 and 61 together consume another six.
theorem cnf_extra (D : Data n S) (bad : ¬4 ∣ n.factorization 11) :
    let W := cnfW n S true
    let J := insert 11 (insert 31 (insert 61 W))
    J ⊆ crdOutside n S ∧
    (∀ p ∈ J, p = 11 ∨ (p ∉ S ∧ p < 2^21)) ∧
    2^((∑ q ∈ W, branchCost q)+7) ∣ ∏ p ∈ J, (crdPower n p+1) := by
  intro W J
  obtain ⟨m11, m61, m31, x61, x31, _⟩ := ctn_chain D bad
  have support : 11 ∈ S ∧ 31 ∉ S ∧ 61 ∉ S := by
    rcases D.shape with e|e <;> rw [e] <;> decide
  have no11 : 11 ∉ W := fun h => (cnf_mem h).2.1 support.1
  have no31 : 31 ∉ W := fun h => ((cnf_mem h).2.2.2 rfl).1 rfl
  have no61 : 61 ∉ W := fun h => ((cnf_mem h).2.2.2 rfl).2 rfl
  refine ⟨?_, ?_, ?_⟩
  · intro p pm
    simp only [J, mem_insert] at pm
    rcases pm with rfl|rfl|rfl|pm
    · exact m11
    · exact m31
    · exact m61
    exact (cnf_mem pm).1
  · intro p pm
    simp only [J, mem_insert] at pm
    rcases pm with rfl|rfl|rfl|pm
    · exact Or.inl rfl
    · exact Or.inr ⟨support.2.1, by decide⟩
    · exact Or.inr ⟨support.2.2, by decide⟩
    exact Or.inr ⟨(cnf_mem pm).2.1, (cnf_mem pm).2.2.1⟩
  have seven : 2^7 ∣ (crdPower n 11+1) * ((crdPower n 31+1) * (crdPower n 61+1)) := by
    rw [x31, x61]
    change (2:ℕ)*64 ∣ _
    exact mul_dvd_mul (even_iff_two_dvd.mp (crd_odd m11).add_one)
      (by decide : 64 ∣ (31+1)*(61+1))
  unfold J
  rw [prod_insert (by simp [no11] : 11 ∉ insert 31 (insert 61 W)),
    prod_insert (by simp [no31] : 31 ∉ insert 61 W), prod_insert no61,
    pow_add, mul_comm _ (2^7), ←mul_assoc (crdPower n 31+1), ←mul_assoc (crdPower n 11+1)]
  exact mul_dvd_mul seven (cnf_shift D true)

/-- All four bases other than 11 are reserved in both cases. The shift
at 11 always consumes one more dyadic place. -/
theorem cnf_budget (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) ≤ 8)
    (ha : a = true ↔ n.factorization 11 = 2) :
    (∑ q ∈ cnfW n S a, branchCost q) + cnfD a ≤
      padicValNat 2 n+1-charge (sourceForest n S 2) 2 := by
  cases a
  · let W := cnfW n S false
    let J := insert 11 W
    have s11 : 11 ∈ S := by rcases D.shape with e|e <;> rw [e] <;> decide
    have m11 := crd_cover D s11
    have no11 : 11 ∉ W := fun h => (cnf_mem h).2.1 s11
    have sub : J ⊆ crdOutside n S := insert_subset m11 (fun _ h => (cnf_mem h).1)
    have room := cnf_reserve D large cost (J := J) (by
      intro p h
      rcases mem_insert.mp h with eq|pm
      · exact Or.inl eq
      exact Or.inr ⟨(cnf_mem pm).2.1, (cnf_mem pm).2.2.1⟩)
    have hit : 2^((∑ q ∈ W, branchCost q)+1) ∣ ∏ p ∈ J, (crdPower n p+1) := by
      unfold J
      rw [prod_insert no11, pow_succ']
      exact mul_dvd_mul (even_iff_two_dvd.mp (crd_odd m11).add_one) (cnf_shift D false)
    have pay := crl_budget D sub hit
    change (∑ q ∈ W, branchCost q) + 9 ≤ _
    omega
  obtain ⟨sub, low, hit⟩ := cnf_extra D (by rw [ha.mp rfl]; decide)
  have room := cnf_reserve D large cost low
  have pay := crl_budget D sub hit
  change (∑ q ∈ cnfW n S true, branchCost q) + 15 ≤ _
  omega

#print axioms cnf_shift
#print axioms cnf_extra
#print axioms cnf_budget

end FiveSeedForest
