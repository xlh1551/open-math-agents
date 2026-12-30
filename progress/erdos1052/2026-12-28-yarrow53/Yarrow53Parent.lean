import Yarrow53Root

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n q : ℕ} {S : Finset ℕ}

/-- An ordinary prime away from the binary side is supplied by a
repeated power or by the shift of a larger ordinary outside prime. -/
theorem yrr_parent (D : Data n S) (qm : q ∈ crdOutside n S \ S) :
    yrrRoot n S q ∨ ∃ p ∈ crdOutside n S \ S, q < p ∧ q ∣ p+1 := by
  let T := sourceForest n S 2
  let O := crdOutside n S
  obtain ⟨qo, out⟩ := mem_sdiff.mp qm
  obtain ⟨eq, pr, res⟩ := crl_plain D qo out
  have prod : q ∣ ∏ p ∈ O, crdPower n p := by
    have dv := dvd_prod_of_mem (crdPower n) qo
    rwa [eq] at dv
  have all : q ∣ aubOdd S T * ∏ p ∈ O, (crdPower n p+1) := by
    rw [show aubOdd S T * (∏ p ∈ O, (crdPower n p+1)) =
      2^kdnM n S * ∏ p ∈ O, crdPower n p from (crd_range D).2.2.2]
    exact dvd_mul_of_dvd_right prod _
  have no : ¬q ∣ aubOdd S T := by
    intro hit
    unfold aubOdd at hit
    obtain ⟨p, pm, pd⟩ := pr.prime.exists_mem_finset_dvd hit
    have pp := ((D.repeated p).mp pm).1
    have same := (Nat.prime_dvd_prime_iff_eq pr pp).mp (pr.dvd_of_dvd_pow pd)
    exact out (same.symm ▸ pm)
  obtain ⟨p, pm, pd⟩ := pr.prime.exists_mem_finset_dvd ((pr.dvd_mul.mp all).resolve_left no)
  by_cases paid : p ∈ S
  · exact Or.inl ⟨p, paid, pd⟩
  obtain ⟨idn, _, rem⟩ := crl_plain D pm paid
  rw [idn] at pd
  have both : 2*q ∣ p+1 := (Nat.coprime_two_left.mpr
    (Nat.odd_iff.mpr (by omega : q%2 = 1))).mul_dvd_of_dvd_of_dvd (by omega) pd
  have bound := Nat.le_of_dvd (Nat.succ_pos p) both
  have big := pr.one_lt
  exact Or.inr ⟨p, mem_sdiff.mpr ⟨pm, paid⟩, by omega, pd⟩

#print axioms yrr_parent

end FiveSeedForest
