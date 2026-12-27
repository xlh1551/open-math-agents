import CarissaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n : ℕ} {S : Finset ℕ}

theorem crl_triple {T : Finset ℕ} {z : ℕ} (zm : z ∈ S) (pos : 0 < charge T z)
    (cost : oddCost S T = 3) :
    ∃ u ∈ S, ∃ v ∈ S, aubOdd S T = z*u*v := by
  have total : (∑ s ∈ S.erase z, charge T s) + charge T z = 3 :=
    (sum_erase_add _ _ zm).trans cost
  have split : aubOdd S T = z^charge T z*aubOdd (S.erase z) T :=
    (mul_prod_erase S (fun s => s^charge T s) zm).symm
  rw [split]
  by_cases one : charge T z = 1
  · have two : oddCost (S.erase z) T = 2 := by unfold oddCost; omega
    obtain ⟨u, um, nz⟩ := exists_ne_zero_of_sum_ne_zero
      (show (∑ s ∈ S.erase z, charge T s) ≠ 0 by omega)
    obtain ⟨v, vm, eq⟩ := aub_pair um (Nat.pos_of_ne_zero nz) two
    exact ⟨u, mem_of_mem_erase um, v, mem_of_mem_erase vm, by rw [one, pow_one, eq, mul_assoc]⟩
  by_cases two : charge T z = 2
  · obtain ⟨u, um, nz⟩ := exists_ne_zero_of_sum_ne_zero
      (show (∑ s ∈ S.erase z, charge T s) ≠ 0 by omega)
    have rest := sum_erase_add (S.erase z) (charge T) um
    refine ⟨z, zm, u, mem_of_mem_erase um, ?_⟩
    unfold aubOdd
    rw [two, sq, prod_eq_single_of_mem u um, show charge T u=1 by omega, pow_one]
    intro s sm ne
    have := single_le_sum (f:=charge T) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,sm⟩)
    rw [show charge T s=0 by omega, pow_zero]
  refine ⟨z, zm, z, zm, ?_⟩
  have zero : ∀ s ∈ S.erase z, charge T s = 0 := by
    intro s sm
    have := single_le_sum (f:=charge T) (fun _ _ => Nat.zero_le _) sm
    omega
  unfold aubOdd
  rw [prod_eq_one (fun s sm => by rw [zero s sm,pow_zero]), mul_one,
    show charge T z=3 by omega, pow_succ, sq]

theorem crl_price (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 3) :
    ∃ z ∈ S, z%3=2 ∧ ∃ u ∈ S, ∃ v ∈ S, aubOdd S (sourceForest n S 2)=z*u*v := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, factors, r, _, rp, rd, _, _, _, _,
    z, zm, res, hit⟩ := aph_complete D large
  have rm : r ∈ sourceForest n S 2 := by
    unfold sourceForest
    rw [canopy_seed]
    exact (factors r rp rd).1
  have zp := (D.repeated z).mp zm
  refine ⟨z, zm, res, crl_triple zm ?_ cost⟩
  exact zp.1.factorization_pos_of_dvd
    (show shiftProduct (sourceForest n S 2) ≠ 0 from
      (prod_pos (fun q (_ : q ∈ sourceForest n S 2) => Nat.succ_pos q)).ne')
    (hit.trans (dvd_prod_of_mem (fun q : ℕ => q+1) rm))

#print axioms crl_triple
#print axioms crl_price

end FiveSeedForest
