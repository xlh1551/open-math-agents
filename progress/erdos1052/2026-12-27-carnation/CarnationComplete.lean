import CarnationPrefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p q m v A B k w h x r s : ℕ} {S : Finset ℕ}

theorem ctn_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 3)
    (high : ∀ s ∈ S.erase 11, 256 ∣ n.factorization s) :
    4 ∣ n.factorization 11 := by
  by_contra bad
  let O := crdOutside n S
  let T := sourceForest n S 2
  let m := padicValNat 2 n+1-charge T 2
  let M := aubOdd S T
  let x := crdPower n 11
  obtain ⟨eleven, mid, last, x61, x31, cases⟩ := ctn_chain D bad
  obtain ⟨h, hh, mode⟩ : ∃ h : ℕ, (h=121 ∨ h=11^6) ∧
      ((h=121 ∧ x=121) ∨ (h=11^6 ∧ h≤x)) := by
    rcases cases with eq | le
    · exact ⟨121, Or.inl rfl, Or.inl ⟨rfl, eq⟩⟩
    exact ⟨11^6, Or.inr rfl, Or.inr ⟨rfl, le⟩⟩
  obtain ⟨t, ht, _, pair⟩ := crl_start D large cost
  have test := ctn_table ht pair hh
  let J : Finset ℕ := {11, 31, 61}
  have sub : J ⊆ O := insert_subset eleven (insert_subset last (singleton_subset_iff.mpr mid))
  have first : 11 ∈ J := mem_insert_self _ _
  have small (p : ℕ) (pm : p ∈ J) (ne : p ≠ 11) : crdPower n p < 2^50 := by
    simp only [J, mem_insert, mem_singleton] at pm
    rcases pm.resolve_left ne with rfl|rfl
    · rw [x31]; decide
    rw [x61]; decide
  have shift : (∏ p ∈ J, (crdPower n p+1)) = (x+1)*(32*62) := by
    simp [J, x, x31, x61]
  have prod : (∏ p ∈ J, crdPower n p) = x*(31*61) := by
    simp [J, x, x31, x61]
  have pay : 2^7 ∣ ∏ p ∈ J, (crdPower n p+1) := by
    rw [shift, show (2:ℕ)^7 = 2*64 by decide]
    exact mul_dvd_mul (even_iff_two_dvd.mp (crd_odd eleven).add_one)
      (by decide : 64 ∣ 32*62)
  by_cases seven : 7 ∈ O
  · have x7 := (crl_plain D seven
      (by rcases D.shape with e|e <;> rw [e] <;> decide)).1
    have lift : ∀ p ∈ insert 7 J, p ≠ 11 → crdPower n p < 2^50 := by
      intro p pm ne
      rcases mem_insert.mp pm with rfl | h
      · rw [x7]; decide
      exact small p h ne
    have outside : 7 ∉ J := by unfold J; decide
    have pay' : 2^10 ∣ ∏ p ∈ insert 7 J, (crdPower n p+1) := by
      rw [prod_insert outside, x7, show (2:ℕ)^10 = 8*2^7 by decide]
      exact mul_dvd_mul (by decide : 8 ∣ 7+1) pay
    obtain ⟨paid, gap⟩ := ctn_prefix D cost high (insert_subset seven sub)
      (mem_insert_of_mem first) lift pay' (Or.inl rfl)
    change 18 ≤ m at paid
    change CtnGap (M * ∏ p ∈ insert 7 J, (crdPower n p+1))
      (2^m * ∏ p ∈ insert 7 J, crdPower n p) (m-10-8) 7 at gap
    rw [prod_insert outside, prod_insert outside, x7, shift, prod,
      show m-10-8=m-18 by omega,
      show M*((7+1)*((x+1)*(32*62))) = M*32*62*8*(x+1) by ring,
      show 2^m*(7*(x*(31*61))) = 2^m*31*61*7*x by ring] at gap
    exact ctn_estimate (by positivity) mode (test.2 paid) gap
  obtain ⟨paid, gap⟩ := ctn_prefix D cost high sub first small pay (Or.inr ⟨rfl, seven⟩)
  change 15 ≤ m at paid
  change CtnGap (M * ∏ p ∈ J, (crdPower n p+1))
    (2^m * ∏ p ∈ J, crdPower n p) (m-7-8) 31 at gap
  rw [shift, prod, show m-7-8=m-15 by omega,
    show M*((x+1)*(32*62)) = M*32*62*(x+1) by ring,
    show 2^m*(x*(31*61)) = 2^m*31*61*x by ring] at gap
  exact ctn_estimate (by positivity) mode (test.1 paid) gap

#print axioms ctn_complete

end FiveSeedForest
