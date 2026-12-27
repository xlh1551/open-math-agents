import CarlinaGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p q m v A B d : ℕ} {S : Finset ℕ}

variable {J : Finset ℕ}

theorem crl_budget (D : Data n S) (sub : J ⊆ crdOutside n S)
    (pay : 2^v ∣ ∏ p ∈ J, (crdPower n p+1)) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    v+(crdOutside n S \ J).card ≤ m := by
  intro m
  let O := crdOutside n S
  let W := O \ J
  have co : Nat.Coprime 2 (∏ p ∈ O, crdPower n p) :=
    Nat.coprime_prod_right_iff.mpr fun _ h => Nat.coprime_two_left.mpr (crd_odd h)
  have hit : 2^W.card ∣ ∏ p ∈ W, (crdPower n p+1) := by
    rw [←prod_const]
    apply prod_dvd_prod_of_dvd
    intro p h
    have := Nat.odd_iff.mp (crd_odd (mem_sdiff.mp h).1)
    omega
  obtain ⟨_, _, _, eq⟩ := crd_range D
  have div : 2^(v+W.card) ∣ 2^m := by
    apply (co.pow_left _).dvd_of_dvd_mul_right
    rw [←eq, pow_add, mul_comm (2^v), ←prod_sdiff sub]
    exact dvd_mul_of_dvd_right (mul_dvd_mul hit pay) _
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (by positivity) div)

theorem crl_room (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 3)
    (high : ∀ s ∈ S.erase 11, 256 ∣ n.factorization s)
    (small : ∀ p ∈ J, crdPower n p < 2^50) :
    let W := crdOutside n S \ J
    8 ≤ (W.filter fun p => 2^50 ≤ crdPower n p).card ∧
      8+(if 11 ∈ J then 0 else 1) ≤ W.card := by
  intro W
  let R := ((crdOutside n S).erase 11).filter fun p => 2^50 ≤ crdPower n p
  have big : 8 ≤ R.card := crl_many D cost high
  have sub : R ⊆ (W.erase 11).filter (fun p => 2^50 ≤ crdPower n p) := by
    intro p pm
    obtain ⟨h, ge⟩ := mem_filter.mp pm
    obtain ⟨ne, po⟩ := mem_erase.mp h
    have out : p ∉ J := fun pj => ge.not_gt (small p pj)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne, mem_sdiff.mpr ⟨po, out⟩⟩, ge⟩
  have eight : 8 ≤ (W.erase 11).card :=
    big.trans (card_le_card (sub.trans (filter_subset _ _)))
  refine ⟨big.trans (card_le_card (sub.trans ?_)), ?_⟩
  · intro p h
    exact mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp h).1, (mem_filter.mp h).2⟩
  split_ifs with h
  · exact eight.trans (card_le_card (erase_subset _ _))
  have hit : 11 ∈ S := by rcases D.shape with e|e <;> rw [e] <;> simp
  have here : 11 ∈ W := mem_sdiff.mpr ⟨crd_cover D hit, h⟩
  have := card_erase_add_one here
  omega

theorem crl_prefix (D : Data n S) (sub : J ⊆ crdOutside n S) :
    let T := sourceForest n S 2
    let W := crdOutside n S \ J
    let m := padicValNat 2 n+1-charge T 2
    let a := aubOdd S T * ∏ p ∈ J, (crdPower n p+1)
    let b := 2^m * ∏ p ∈ J, crdPower n p
    0 < b ∧ a * (∏ p ∈ W, (crdPower n p+1)) = b * ∏ p ∈ W, crdPower n p := by
  intro T W m a b
  refine ⟨Nat.mul_pos (Nat.two_pow_pos m) (prod_pos (fun _ h => crd_pos n (sub h))), ?_⟩
  unfold a b W
  rw [mul_assoc, mul_assoc (2^m), mul_comm (∏ p ∈ J, (crdPower n p+1)),
    mul_comm (∏ p ∈ J, crdPower n p), prod_sdiff sub, prod_sdiff sub]
  exact (crd_range D).2.2.2

#print axioms crl_budget
#print axioms crl_room
#print axioms crl_prefix

end FiveSeedForest
