import CentaureaTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s q : ℕ} {S : Finset ℕ}

theorem ctr_member (h : q ∈ cedPaid n S) : q ∈ anchorForest n S :=
  (mem_filter.mp (mem_filter.mp h).1).1

theorem ctr_nonneg (D : Data n S) (h : q ∈ cedPaid n S) : 0 ≤ cedY q :=
  ced_nonneg (ced_spec D (ced_anchor n S (ctr_member h))).1.one_lt

theorem ctr_no_five (D : Data n S) (h : q ∈ cedPaid n S) : ¬5 ∣ q+1 := by
  intro hit
  obtain ⟨pm, ne, out⟩ := mem_filter.mp (arc_ordinary n S (ctr_member h))
  exact D.noFive (ordinary_successor D (Nat.prime_of_mem_primeFactors pm) ne out
    (Nat.dvd_of_mem_primeFactors pm) Nat.prime_five (by decide) hit)

theorem ctr_cut {u : ℕ} (pos : 0 < u) (big : u ≤ q+1) :
    1-2*((1:ℚ)/u) ≤ cedY q := by
  have p : (0:ℚ) < u := by exact_mod_cast pos
  have le : (u:ℚ) ≤ q+1 := by exact_mod_cast big
  apply le_trans _ (ced_loss q)
  linarith only [one_div_le_one_div_of_le p le]

-- Write q+1=ks. The residue of q fixes k modulo six, and k=10 is
-- impossible. Apart from the first value this gives k≥16 or k≥8.
theorem ctr_later (D : Data n S) (sm : s ∈ S) (h : q ∈ cedPaid n S)
    (dv : s ∣ q+1) (ne : q ≠ ctrBase s) : ctrLater s ≤ cedY q := by
  have res := (ced_spec D (ced_anchor n S (ctr_member h))).2
  have no := ctr_no_five D h
  obtain ⟨k, eq⟩ := dv
  have miss : k ≠ 10 := by
    intro e
    apply no
    rw [eq, e]
    exact dvd_mul_of_dvd_right (by decide : 5 ∣ 10) _
  rcases ctr_cases D sm with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [ctrBase] at ne
  · exact le_trans (by norm_num [ctrLater]) (ctr_cut (u:=176) (by decide) (by omega))
  · exact le_trans (by norm_num [ctrLater]) (ctr_cut (u:=272) (by decide) (by omega))
  · exact le_trans (by norm_num [ctrLater]) (ctr_cut (u:=152) (by decide) (by omega))
  · exact le_trans (by norm_num [ctrLater]) (ctr_cut (u:=164) (by decide) (by omega))
  · exact le_trans (by norm_num [ctrLater]) (ctr_cut (u:=212) (by decide) (by omega))
  exact le_trans (by norm_num [ctrLater]) (ctr_cut (u:=632) (by decide) (by omega))

#print axioms ctr_member
#print axioms ctr_nonneg
#print axioms ctr_no_five
#print axioms ctr_cut
#print axioms ctr_later

end FiveSeedForest
