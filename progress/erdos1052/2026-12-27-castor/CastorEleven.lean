import CastorChain

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n A B : ℕ} {S : Finset ℕ}

theorem csr_tail (W : Finset ℕ) (x : ℕ → ℕ)
    (many : 6 ≤ (W.filter fun p => 2^50 ≤ x p).card) (few : W.card ≤ 6)
    (pos : 0 < B) (eq : A * (∏ p ∈ W, (x p+1)) = B * ∏ p ∈ W, x p)
    (drop : 5*A ≤ 4*B) : False := by
  have same : (W.filter fun p => 2^50 ≤ x p) = W :=
    eq_of_subset_of_card_le (filter_subset _ _) (few.trans many)
  rw [same] at many
  obtain ⟨q, mem, low⟩ := W.exists_min_image x (card_pos.mp (by omega))
  have high : 2^50 ≤ x q := (mem_filter.mp (show q ∈ W.filter fun p => 2^50 ≤ x p
    from same.symm ▸ mem)).2
  obtain ⟨_, _, bound⟩ := crd_min W x pos mem low eq
  have up := (Nat.mul_le_mul_left (B-A) (Nat.succ_le_succ high)).trans
    (bound.trans (Nat.mul_le_mul_right B few))
  omega

theorem csr_eleven (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 3) :
    4 ∣ n.factorization 11 := by
  by_contra bad
  let O := crdOutside n S
  let J : Finset ℕ := {17, 11, 31, 61, 7, 157, 41761}
  let W := O \ J
  let T := sourceForest n S 2
  let m := padicValNat 2 n+1-charge T 2
  let M := aubOdd S T
  let x := crdPower n 17
  let y := crdPower n 11
  obtain ⟨b17, b7, b157, b41761, x7, x157, x41761, hx, _⟩ := csr_chain D large cost
  obtain ⟨b11, b61, b31, x61, x31, cases⟩ := ctn_chain D bad
  have hy : 121 ≤ y := by
    change y = 121 ∨ 11^6 ≤ y at cases
    omega
  have sub : J ⊆ O := insert_subset b17 (insert_subset b11 (insert_subset b31
    (insert_subset b61 (insert_subset b7 (insert_subset b157 (singleton_subset_iff.mpr b41761))))))
  have many : 6 ≤ (W.filter fun p => 2^50 ≤ crdPower n p).card := by
    apply (csr_six D cost).trans
    apply card_le_card
    intro p h
    obtain ⟨po, tall⟩ := mem_filter.mp h
    obtain ⟨mem, out⟩ := mem_sdiff.mp po
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem, ?_⟩, tall⟩
    intro pm
    simp only [J, mem_insert, mem_singleton] at pm out
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact out (Or.inr rfl)
    · exact out (Or.inl rfl)
    all_goals simp only [x31, x61, x7, x157, x41761] at tall
    all_goals omega
  have shift : (∏ p ∈ J, (crdPower n p+1)) = (x+1)*((y+1)*(32*(62*(8*(158*41762))))) := by
    simp [J, x, y, x7, x157, x41761, x31, x61]
  have prod : (∏ p ∈ J, crdPower n p) = x*(y*(31*(61*(7*(157*41761)))) ) := by
    simp [J, x, y, x7, x157, x41761, x31, x61]
  have pay : 2^13 ∣ ∏ p ∈ J, (crdPower n p+1) := by
    rw [shift, show (2:ℕ)^13 = 2*(2*2048) by decide]
    exact mul_dvd_mul (even_iff_two_dvd.mp (crd_odd b17).add_one)
      (mul_dvd_mul (even_iff_two_dvd.mp (crd_odd b11).add_one)
        (by decide : 2048 ∣ 32*(62*(8*(158*41762)))))
  have budget : 13+W.card ≤ m := crl_budget D sub pay
  have count : 6 ≤ W.card := many.trans (card_le_card (filter_subset _ _))
  obtain ⟨t, ht, _, pair⟩ := crl_start D large cost
  obtain ⟨price, charge⟩ : M = 330773 ∧ m = 19 := csr_price ht pair (by omega)
  obtain ⟨pos, eq⟩ := crl_prefix D sub
  apply csr_tail W (crdPower n) many (by omega) pos eq
  change 5*(M * ∏ p ∈ J, (crdPower n p+1)) ≤ 4*(2^m * ∏ p ∈ J, crdPower n p)
  rw [price, charge, shift, prod]
  exact csr_drop hx hy

#print axioms csr_tail
#print axioms csr_eleven

end FiveSeedForest
