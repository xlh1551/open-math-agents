import CarnationEstimate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p q m v A B k w h x r s : ℕ} {S : Finset ℕ}

theorem ctn_force (D : Data n S) (qp : q.Prime) (ne : q ≠ 2)
    (pm : p ∈ crdOutside n S) (hit : q ∣ crdPower n p + 1) :
    q ∈ crdOutside n S := by
  let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
  have dv : q ∣ 2^m * ∏ r ∈ crdOutside n S, crdPower n r := by
    rw [←(crd_range D).2.2.2]
    exact hit.trans (dvd_mul_of_dvd_right
      (dvd_prod_of_mem (fun r => crdPower n r+1) pm) _)
  have avoid : ¬ q ∣ 2^m := fun h =>
    ne ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow h))
  have prod := (qp.dvd_mul.mp dv).resolve_left avoid
  obtain ⟨r, rm, rd⟩ := qp.prime.exists_mem_finset_dvd prod
  have rp := Nat.prime_of_mem_primeFactors (mem_sdiff.mp rm).1
  have eq := (Nat.prime_dvd_prime_iff_eq qp rp).mp (qp.dvd_of_dvd_pow rd)
  exact eq.symm ▸ rm

theorem ctn_chain (D : Data n S) (bad : ¬4 ∣ n.factorization 11) :
    11 ∈ crdOutside n S ∧ 61 ∈ crdOutside n S ∧ 31 ∈ crdOutside n S ∧
    crdPower n 61 = 61 ∧ crdPower n 31 = 31 ∧
    (crdPower n 11 = 121 ∨ 11^6 ≤ crdPower n 11) := by
  have h : 11 ∈ S ∧ 61 ∉ S ∧ 31 ∉ S := by
    rcases D.shape with e|e <;> rw [e] <;> decide
  have first := crd_cover D h.1
  have even := D.evenRepeated 11 h.1 (by decide)
  let b := n.factorization 11 / 4
  have form : n.factorization 11 = 2*(2*b+1) := by unfold b; omega
  have hit : 61 ∣ crdPower n 11 + 1 := by
    have odd : Odd (2*b+1) := ⟨b, rfl⟩
    have pow := odd.nat_add_dvd_pow_add_pow (11^2) 1
    rw [one_pow] at pow
    rw [crdPower, form, pow_mul]
    exact (by decide : 61 ∣ 11^2+1).trans pow
  have mid := ctn_force D (by norm_num : Nat.Prime 61) (by decide) first hit
  have x := (crl_plain D mid h.2.1).1
  have last := ctn_force D (by norm_num : Nat.Prime 31) (by decide) mid (by rw [x]; decide)
  refine ⟨first, mid, last, x, (crl_plain D last h.2.2).1, ?_⟩
  by_cases two : n.factorization 11 = 2
  · left
    rw [crdPower, two]
    decide
  exact Or.inr (Nat.pow_le_pow_right (by decide : 0 < 11) (show 6 ≤ n.factorization 11 by omega))

theorem ctn_floor (D : Data n S) (high : ∀ s ∈ S.erase 11, 256 ∣ n.factorization s)
    (mem : q ∈ crdOutside n S) (ne : q ≠ 11) (small : crdPower n q < 2^50) :
    7 ≤ crdPower n q ∧ (7 ∉ crdOutside n S → 31 ≤ crdPower n q) := by
  obtain ⟨out, same, pr, res⟩ :=
    (crl_class D high mem small).resolve_left (fun h => ne h.1)
  rw [same]
  have lo := pr.two_le
  refine ⟨by omega, ?_⟩
  intro miss
  have seven : q ≠ 7 := fun e => miss (e ▸ mem)
  have thirteen : q ≠ 13 := fun e => miss (ctn_force D (by norm_num : Nat.Prime 7)
    (by decide) mem (by rw [same, e]; decide))
  have nineteen : q ≠ 19 := by
    rintro rfl
    exact out (by rcases D.shape with e|e <;> rw [e] <;> decide)
  have twentyfive : q ≠ 25 := by
    rintro rfl
    norm_num at pr
  omega

#print axioms ctn_force
#print axioms ctn_chain
#print axioms ctn_floor

end FiveSeedForest
