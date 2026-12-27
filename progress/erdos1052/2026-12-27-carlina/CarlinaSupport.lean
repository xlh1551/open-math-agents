import CarlinaPrefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p q m v A B d : ℕ} {S : Finset ℕ}

variable {J : Finset ℕ}

theorem crl_plain (D : Data n S) (mem : q ∈ crdOutside n S) (out : q ∉ S) :
    crdPower n q = q ∧ q.Prime ∧ q%6 = 1 := by
  obtain ⟨pm, avoid⟩ := mem_sdiff.mp mem
  have pr := Nat.prime_of_mem_primeFactors pm
  have ne : q ≠ 2 := fun h => avoid (mem_insert.mpr (Or.inl h))
  have three : 3 ∈ sourceForest n S 2 := by
    unfold sourceForest
    rw [canopy_seed]
    apply (arn_start D).base.inside 3 Nat.prime_three
    rw [arn_identity (arn_start D).odd]
    exact dvd_mul_right _ _
  have diff : q ≠ 3 := fun h => avoid (mem_insert_of_mem (h.symm ▸ three))
  have miss : ¬3 ∣ q := fun dv => diff ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp dv).symm
  have one := simple D pr ne (Nat.dvd_of_mem_primeFactors pm) out
  have res := D.simpleResidue q pm ne one
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two ne)
  exact ⟨by rw [crdPower, one, pow_one], pr, by omega⟩

theorem crl_class (D : Data n S) (high : ∀ s ∈ S.erase 11, 256 ∣ n.factorization s)
    (mem : q ∈ crdOutside n S) (small : crdPower n q < 2^50) :
    (q = 11 ∧ ∃ k : ℕ, 0 < k ∧ crdPower n q = 121^k) ∨
      (q ∉ S ∧ crdPower n q = q ∧ q.Prime ∧ q%6 = 1) := by
  by_cases sm : q ∈ S
  · have hit : q = 11 := by
      by_contra ne
      have h : q ∈ S.erase 11 := mem_erase.mpr ⟨ne, sm⟩
      exact small.not_ge ((by decide : (2:ℕ)^50 ≤ 2^1024).trans
        (crs_height D h (high q h)))
    subst q
    have pos := (Nat.prime_of_mem_primeFactors (mem_sdiff.mp mem).1).factorization_pos_of_dvd
      D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp mem).1)
    have even := D.evenRepeated 11 sm (by decide)
    refine Or.inl ⟨rfl, n.factorization 11 / 2, by omega, ?_⟩
    rw [crdPower, show (121:ℕ) = 11^2 by decide, ←pow_mul,
      show 2*(n.factorization 11 / 2) = n.factorization 11 by omega]
  exact Or.inr ⟨sm, crl_plain D mem sm⟩

-- An ordinary prime dividing the next shift has already appeared.
theorem crl_support (D : Data n S) (sub : J ⊆ crdOutside n S)
    (mem : q ∈ crdOutside n S \ J)
    (low : ∀ p ∈ crdOutside n S \ J, crdPower n q ≤ crdPower n p) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    crdPower n q+1 ∣ 2^m * ((∏ s ∈ S, crdPower n s) * ∏ p ∈ J \ S, p) := by
  intro m
  let O := crdOutside n S
  let F := crdPower n q+1
  have pr (p : ℕ) (pm : p ∈ O) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp pm).1
  have qm := (mem_sdiff.mp mem).1
  have div : F ∣ 2^m * ∏ p ∈ O, crdPower n p := by
    rw [←(crd_range D).2.2.2]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p => crdPower n p+1) qm) _
  have cover : O.filter (fun p => p ∣ F) ⊆ S ∪ (J \ S) := by
    intro p h
    obtain ⟨pm, pd⟩ := mem_filter.mp h
    by_cases sm : p ∈ S
    · exact mem_union.mpr (Or.inl sm)
    refine mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨?_, sm⟩))
    by_contra out
    have ge := low p (mem_sdiff.mpr ⟨pm, out⟩)
    rw [(crl_plain D pm sm).1] at ge
    have ne : p ≠ 2 := fun e => (mem_sdiff.mp pm).2 (mem_insert.mpr (Or.inl e))
    have both := (Nat.coprime_two_left.mpr ((pr p pm).odd_of_ne_two ne)).mul_dvd_of_dvd_of_dvd
      (even_iff_two_dvd.mp (crd_odd qm).add_one) pd
    have upper := Nat.le_of_dvd (Nat.succ_pos (crdPower n q)) both
    have := (pr p pm).two_le
    omega
  have dis : Disjoint S (J \ S) :=
    disjoint_left.mpr (fun _ sm h => (mem_sdiff.mp h).2 sm)
  have same : (∏ p ∈ J \ S, crdPower n p) = ∏ p ∈ J \ S, p :=
    prod_congr rfl (fun p h => (crl_plain D (sub (mem_sdiff.mp h).1) (mem_sdiff.mp h).2).1)
  have hit := prod_dvd_prod_of_subset _ _ (crdPower n) cover
  rw [prod_union dis, same] at hit
  exact (crs_supply O pr div).trans (Nat.mul_dvd_mul_left _ hit)

#print axioms crl_plain
#print axioms crl_class
#print axioms crl_support

end FiveSeedForest
