import CarissaOrder

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s q m : ℕ} {S : Finset ℕ}

-- Keep exactly the outside bases that divide the given shift.
theorem crs_supply {F : ℕ} (O : Finset ℕ) (pr : ∀ p ∈ O, p.Prime)
    (div : F ∣ 2^m * ∏ p ∈ O, crdPower n p) :
    F ∣ 2^m * ∏ p ∈ O.filter (fun p => p ∣ F), crdPower n p := by
  let L := O.filter fun p => p ∣ F
  have sub : L ⊆ O := filter_subset _ _
  have co : Nat.Coprime F (∏ p ∈ O \ L, crdPower n p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p h
    obtain ⟨pm, out⟩ := mem_sdiff.mp h
    have miss : ¬p ∣ F := fun dv => out (mem_filter.mpr ⟨pm, dv⟩)
    exact ((pr p pm).coprime_iff_not_dvd.mpr miss).symm.pow_right _
  have split : (∏ p ∈ L, crdPower n p) * (∏ p ∈ O \ L, crdPower n p) =
      ∏ p ∈ O, crdPower n p := by rw [mul_comm, prod_sdiff sub]
  rw [←split, ←mul_assoc] at div
  exact co.dvd_of_dvd_mul_right div

theorem crs_root (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 3)
    (sm : s ∈ S.erase 11) (high : 256 ∣ n.factorization s) :
    ∃ q ∈ crdOutside n S, q ∉ S ∧ 2^50 ≤ crdPower n q ∧ q ∣ crdPower n s+1 := by
  let O := crdOutside n S
  let F := crdPower n s+1
  let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
  let L := O.filter fun p => p ∣ F
  have pr (p : ℕ) (pm : p ∈ O) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp pm).1
  obtain ⟨sub, count, _, eq⟩ := crd_range D
  have cap : m ≤ 19 := crs_three D cost
  have bound : L.card ≤ 19 :=
    (card_le_card (show L ⊆ O from filter_subset _ _)).trans (count.trans cap)
  have div : F ∣ 2^m * ∏ p ∈ O, crdPower n p := by
    rw [←eq]
    exact dvd_mul_of_dvd_right
      (dvd_prod_of_mem (fun p => crdPower n p+1) (sub (mem_erase.mp sm).2)) _
  have hit : F ∣ 2^m * ∏ p ∈ L, crdPower n p := crs_supply O pr div
  by_contra! bad
  have small (p : ℕ) (pm : p ∈ L) : crdPower n p ≤ 2^50 := by
    obtain ⟨po, ph⟩ := mem_filter.mp pm
    have out : p ∉ S := fun ps => crs_avoid D high ps ph
    exact le_of_not_gt (fun gt => bad p po out gt.le ph)
  have low : 2^1024 < F := Nat.lt_succ_of_le (crs_height D sm high)
  have nz : 0 < ∏ p ∈ L, crdPower n p :=
    prod_pos (fun _ pm => crd_pos n (mem_filter.mp pm).1)
  have limit : (∏ p ∈ L, crdPower n p) ≤ (2^50)^19 := calc
    _ ≤ ∏ _p ∈ L, (2:ℕ)^50 := prod_le_prod' small
    _ = (2^50)^L.card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) bound
  have up := (Nat.le_of_dvd (Nat.mul_pos (Nat.two_pow_pos m) nz) hit).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) cap) limit)
  exact low.not_ge (up.trans (by decide))

#print axioms crs_supply
#print axioms crs_root

end FiveSeedForest
