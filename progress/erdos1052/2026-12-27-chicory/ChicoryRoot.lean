import ChervilComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

variable {s : ℕ}

-- Every odd divisor of the shift lying in O is outside S. The five
-- repeated bases therefore occupy no places in the short divisor list.
theorem chc_root (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 4)
    (sm : s ∈ S) (high : 256 ∣ n.factorization s)
    (height : 2^1025 ≤ crdPower n s) :
    ∃ q ∈ crdOutside n S, q ∉ S ∧ 2^50 ≤ crdPower n q ∧ q ∣ crdPower n s+1 := by
  let O := crdOutside n S
  let F := crdPower n s+1
  let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
  let L := O.filter fun p => p ∣ F
  have pr (p : ℕ) (pm : p ∈ O) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp pm).1
  obtain ⟨sub, count, _, eq⟩ := crd_range D
  have cap : m ≤ 25 := chv_cap D cost
  have five : S.card = 5 := by rcases D.shape with h|h <;> rw [h] <;> decide
  have away : L ⊆ O \ S := by
    intro p h
    obtain ⟨po, ph⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨po, fun ps => crs_avoid D high ps ph⟩
  have bound : L.card ≤ 20 := by
    have total : O.card ≤ 25 := count.trans cap
    have split : (O \ S).card + S.card = O.card := card_sdiff_add_card_eq_card sub
    exact (card_le_card away).trans (by omega)
  have div : F ∣ 2^m * ∏ p ∈ O, crdPower n p := by
    rw [←eq]
    exact dvd_mul_of_dvd_right
      (dvd_prod_of_mem (fun p => crdPower n p+1) (sub sm)) _
  have hit : F ∣ 2^m * ∏ p ∈ L, crdPower n p := crs_supply O pr div
  by_contra! bad
  have small (p : ℕ) (pm : p ∈ L) : crdPower n p ≤ 2^50 := by
    obtain ⟨po, ph⟩ := mem_filter.mp pm
    have out : p ∉ S := fun ps => crs_avoid D high ps ph
    exact le_of_not_gt (fun gt => bad p po out gt.le ph)
  have low : 2^1025 < F := Nat.lt_succ_of_le height
  have nz : 0 < ∏ p ∈ L, crdPower n p :=
    prod_pos (fun _ pm => crd_pos n (mem_filter.mp pm).1)
  have limit : (∏ p ∈ L, crdPower n p) ≤ (2^50)^20 := calc
    _ ≤ ∏ _p ∈ L, (2:ℕ)^50 := prod_le_prod' small
    _ = (2^50)^L.card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) bound
  have up := (Nat.le_of_dvd (Nat.mul_pos (Nat.two_pow_pos m) nz) hit).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) cap) limit)
  exact low.not_ge (up.trans (by decide))


theorem chc_height (D : Data n S) (sm : s ∈ S.erase 11)
    (high : 256 ∣ n.factorization s) : 2^1025 ≤ crdPower n s := by
  obtain ⟨ne, mem⟩ := mem_erase.mp sm
  have lo : 17 ≤ s := by
    rcases ctr_cases D mem with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have pm := (mem_sdiff.mp (crd_cover D mem)).1
  have pos := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd
    D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors pm)
  exact (by decide : (2:ℕ)^1025 ≤ 17^256).trans
    ((Nat.pow_le_pow_left lo 256).trans (Nat.pow_le_pow_right (by omega) (Nat.le_of_dvd pos high)))

theorem chc_eleven (D : Data n S) (high : 4 ∣ n.factorization 11) :
    256 ∣ n.factorization 11 ∧ 2^1025 ≤ crdPower n 11 := by
  have dv := cne_bridge D high
  have sm : 11 ∈ S := by rcases D.shape with e|e <;> rw [e] <;> decide
  have pm := (mem_sdiff.mp (crd_cover D sm)).1
  have pos := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd
    D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors pm)
  exact ⟨(by decide : 256 ∣ 512).trans dv, (by decide : (2:ℕ)^1025 ≤ 11^512).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_dvd pos dv))⟩

#print axioms chc_root
#print axioms chc_height
#print axioms chc_eleven

end FiveSeedForest
