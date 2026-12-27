import CinerariaOutside

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ} {a b : Bool}

def cinD (a : Bool) : ℕ := if a then 15 else 10

theorem cin_shift (D : Data n S) (a : Bool) :
    2^(∑ q ∈ cinW n S a, branchCost q) ∣ ∏ q ∈ cinW n S a, (crdPower n q+1) := by
  rw [←prod_pow_eq_pow_sum]
  apply prod_dvd_prod_of_dvd
  intro q qm
  obtain ⟨po, out, _⟩ := cin_mem qm
  rw [(crl_plain D po out).1]
  exact (padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).mpr le_rfl

-- When 11 is exceptional, its power consumes at least one dyadic place.
-- The shifts at 31 and 61 together consume another six.
theorem cin_extra (D : Data n S) (bad : ¬4 ∣ n.factorization 11) :
    let W := cinW n S true
    let J := insert 11 (insert 31 (insert 61 W))
    J ⊆ crdOutside n S ∧
    (∀ p ∈ J, p = 11 ∨ (p ∉ S ∧ p < 2^32)) ∧
    2^((∑ q ∈ W, branchCost q)+7) ∣ ∏ p ∈ J, (crdPower n p+1) := by
  intro W J
  obtain ⟨m11, m61, m31, x61, x31, _⟩ := ctn_chain D bad
  have support : 11 ∈ S ∧ 31 ∉ S ∧ 61 ∉ S := by
    rcases D.shape with e|e <;> rw [e] <;> decide
  have no11 : 11 ∉ W := fun h => (cin_mem h).2.1 support.1
  have no31 : 31 ∉ W := fun h => ((cin_mem h).2.2.2 rfl).1 rfl
  have no61 : 61 ∉ W := fun h => ((cin_mem h).2.2.2 rfl).2 rfl
  refine ⟨?_, ?_, ?_⟩
  · intro p pm
    simp only [J, mem_insert] at pm
    rcases pm with rfl|rfl|rfl|pm
    · exact m11
    · exact m31
    · exact m61
    exact (cin_mem pm).1
  · intro p pm
    simp only [J, mem_insert] at pm
    rcases pm with rfl|rfl|rfl|pm
    · exact Or.inl rfl
    · exact Or.inr ⟨support.2.1, by decide⟩
    · exact Or.inr ⟨support.2.2, by decide⟩
    exact Or.inr ⟨(cin_mem pm).2.1, (cin_mem pm).2.2.1⟩
  have seven : 2^7 ∣ (crdPower n 11+1) * ((crdPower n 31+1) * (crdPower n 61+1)) := by
    rw [x31, x61]
    change (2:ℕ)*64 ∣ _
    exact mul_dvd_mul (even_iff_two_dvd.mp (crd_odd m11).add_one)
      (by decide : 64 ∣ (31+1)*(61+1))
  unfold J
  rw [prod_insert (by simp [no11] : 11 ∉ insert 31 (insert 61 W)),
    prod_insert (by simp [no31] : 31 ∉ insert 61 W), prod_insert no61,
    pow_add, mul_comm _ (2^7), ←mul_assoc (crdPower n 31+1), ←mul_assoc (crdPower n 11+1)]
  exact mul_dvd_mul seven (cin_shift D true)

theorem cin_budget (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 5)
    (ha : a = true ↔ ¬4 ∣ n.factorization 11)
    (hb : b = true ↔ ¬8 ∣ n.factorization 17) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    (∑ q ∈ cinW n S a, branchCost q) + cinD a ≤ m + (if b then 2 else 0) := by
  intro m
  cases a
  · have sub : cinW n S false ⊆ crdOutside n S := fun _ h => (cin_mem h).1
    have room := cin_reserve D cost ha hb (J := cinW n S false)
      (fun _ h => Or.inr ⟨(cin_mem h).2.1, (cin_mem h).2.2.1⟩)
    have pay := crl_budget D sub (cin_shift D false)
    cases b <;> norm_num [chcOff, cinD] at room ⊢ <;> omega
  obtain ⟨sub, low, hit⟩ := cin_extra D (ha.mp rfl)
  have room := cin_reserve D cost ha hb (J := insert 11 (insert 31 (insert 61 (cinW n S true))))
    (fun p pm => (low p pm).imp_left (fun eq => ⟨eq, rfl⟩))
  have pay := crl_budget D sub hit
  cases b <;> norm_num [chcOff, cinD] at room ⊢ <;> omega

#print axioms cin_shift
#print axioms cin_extra
#print axioms cin_budget

end FiveSeedForest
