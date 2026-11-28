import UnitaryCheckedBase
namespace UnitaryFiveLeaf
open UnitaryCheckedBase
def weight (q : ℕ) : ℚ := if q = 19 then 800/729 else ((q:ℚ)+1)/((q:ℚ)-1)

/-- Every eligible leaf below 499 is 19, 79 or 199. A bounded check inspects the odd prime
factors of its successor. -/
theorem small {q : ℕ} (hq : q.Prime) (h5 : 5 ∣ q+1)
    (hw : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) (hlt : q<499) :
    q=19 ∨ q=79 ∨ q=199 := by
  have cert : ∀ n : Fin 499, n.val.Prime → 5 ∣ n.val+1 →
      (∀ c : Fin 501, c.val.Prime → c.val ≠ 2 → c.val ∣ n.val+1 → c.val=5) →
      n.val=19 ∨ n.val=79 ∨ n.val=199 := by decide +kernel
  exact cert ⟨q,hlt⟩ hq h5 (fun c => hw c.val)

theorem prod_bound {S : Finset ℕ} {b : ℚ} {d : ℕ} (hb : 1 ≤ b) (hc : S.card ≤ d)
    (hw : ∀ q ∈ S, 0 ≤ weight q ∧ weight q ≤ b) : (∏ q ∈ S, weight q) ≤ b^d := by
  calc
    _ ≤ ∏ _q ∈ S, b := Finset.prod_le_prod (fun q h => (hw q h).1) (fun q h => (hw q h).2)
    _ = b^S.card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ hb hc

theorem ledger : ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ 5 ∣ q + 1 ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5)) →
    (¬ 5 ^ 3 ∣ ∏ q ∈ L, (q + 1)) → ¬ (19 ∈ L ∧ 79 ∈ L) →
    (∏ q ∈ L, (if q = 19 then (800 / 729 : ℚ) else ((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤
      (800 / 729) * (500 / 498) := by
  intro L hL h5 hp
  change (∏ p ∈ L, weight p) ≤ _
  have hdvd : 5^L.card ∣ ∏ q ∈ L, (q+1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p h => (hL p h).2.1
  have card : L.card ≤ 2 := by
    by_contra h
    exact h5 ((pow_dvd_pow 5 (by omega : 3≤L.card)).trans hdvd)
  by_cases h19 : 19 ∈ L
  · have h79 : 79 ∉ L := fun h => hp ⟨h19,h⟩
    have h199 : 199 ∉ L := by
      intro h
      have hsub : ({19,199} : Finset ℕ) ⊆ L := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h19
        · exact Finset.mem_singleton.mp hx ▸ h
      have hd := Finset.prod_dvd_prod_of_subset _ _ (fun p => p+1) hsub
      exact h5 ((by decide : 5^3 ∣ ∏ p ∈ ({19,199} : Finset ℕ), (p+1)).trans hd)
    have hbound := prod_bound (S:=L.erase 19) (b:=500/498) (d:=1) (by norm_num)
      (by rw [Finset.card_erase_of_mem h19]; omega) (fun q hq => by
        have hmem := Finset.mem_of_mem_erase hq
        have hne := Finset.ne_of_mem_erase hq
        have h499 : 499 ≤ q := by
          by_contra hh
          rcases small (hL q hmem).1 (hL q hmem).2.1 (hL q hmem).2.2 (by omega) with rfl|rfl|rfl
          · exact hne rfl
          · exact h79 hmem
          · exact h199 hmem
        rw [weight,if_neg hne]
        exact ⟨B_nonneg (by omega), by convert B_anti (by decide : 2≤499) h499 using 1 <;> norm_num⟩)
    rw [← Finset.mul_prod_erase L weight h19]
    simpa [weight, pow_one] using mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℚ)≤800/729)
  · have hbound := prod_bound (S:=L) (b:=80/78) (d:=2) (by norm_num) card (fun q hq => by
        have hne : q≠19 := fun e => h19 (e ▸ hq)
        have h79 : 79 ≤ q := by
          by_contra hh
          rcases small (hL q hq).1 (hL q hq).2.1 (hL q hq).2.2 (by omega) with h|h|h <;> omega
        rw [weight,if_neg hne]
        exact ⟨B_nonneg (by omega), by convert B_anti (by decide : 2≤79) h79 using 1 <;> norm_num⟩)
    exact hbound.trans (by norm_num)
#print axioms small
#print axioms ledger
end UnitaryFiveLeaf
