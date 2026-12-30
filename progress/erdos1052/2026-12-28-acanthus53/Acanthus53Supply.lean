import Acanthus53Factor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

variable {n s q : ℕ} {S : Finset ℕ} {z : Σ _s : ℕ, ℕ}

/-- The base is part of the index, so equal cyclotomic indices at different
bases are counted separately. -/
noncomputable def acnPairs (n : ℕ) (S : Finset ℕ) : Finset (Σ _s : ℕ, ℕ) :=
  S.sigma fun s => acnIndices (n.factorization s)

noncomputable def acnFactor (z : Σ _s : ℕ, ℕ) := acnValue z.1 z.2

theorem acn_base (D : Data n S) (sm : s ∈ S) :
    3 ≤ s ∧ 0 < n.factorization s := by
  obtain ⟨pr, ne, sq⟩ := (D.repeated s).mp sm
  have low := pr.two_le
  exact ⟨by omega, pr.factorization_pos_of_dvd D.perfect.2.ne'
    ((dvd_pow_self s (by decide : 2 ≠ 0)).trans sq)⟩

theorem acn_total (D : Data n S) :
    ∏ z ∈ acnPairs n S, acnFactor z = ∏ s ∈ S, (crdPower n s+1) := by
  rw [acnPairs, prod_sigma]
  apply prod_congr rfl
  intro s sm
  obtain ⟨low, pos⟩ := acn_base D sm
  exact acn_product (by omega : 1 < s) pos

/-- An odd prime in a cyclotomic factor is forced outside the binary
forest, and the repeated bases are excluded by the shift obstruction. -/
theorem acn_supply (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (zm : z ∈ acnPairs n S) :
    ∃ q ∈ crdOutside n S \ S, yrrRoot n S q ∧ q ∣ acnFactor z := by
  obtain ⟨sm, m⟩ := mem_sigma.mp zm
  obtain ⟨low, pos⟩ := acn_base D sm
  obtain ⟨q, pr, hit, odd⟩ := acn_prime low pos (cst_even D sm) m
  have ne : q ≠ 2 := by have := Nat.odd_iff.mp odd; omega
  have dv : q ∣ crdPower n z.1+1 := by
    rw [crdPower, ←acn_product (by omega : 1 < z.1) pos]
    exact hit.trans (dvd_prod_of_mem (acnValue z.1) m)
  have mem := ctn_force D pr ne (crd_cover D sm) dv
  have out : q ∉ S := fun h => euc_avoid D large shape sm h dv
  exact ⟨q, mem_sdiff.mpr ⟨mem, out⟩, ⟨z.1, sm, dv⟩, hit⟩

/-- An ordinary outside prime can occur at most once in the full
product of cyclotomic factors. -/
theorem acn_once (D : Data n S) (qm : q ∈ crdOutside n S \ S) :
    ¬q^2 ∣ ∏ z ∈ acnPairs n S, acnFactor z := by
  rw [acn_total D]
  obtain ⟨m, out⟩ := mem_sdiff.mp qm
  obtain ⟨_, pr, res⟩ := crl_plain D m out
  have odd := Nat.odd_iff.mpr (by omega : q%2 = 1)
  intro dv
  have pay : q^2 ∣ 2*n := by
    rw [←(crd_split D).2]
    exact dvd_mul_of_dvd_left (dv.trans
      (prod_dvd_prod_of_subset _ _ (fun p => crdPower n p+1) (crd_cover D))) _
  have sq := ((Nat.coprime_two_right.mpr odd).pow_left 2).dvd_of_dvd_mul_left pay
  exact out ((D.repeated q).mpr ⟨pr, by omega, sq⟩)

#print axioms acn_base
#print axioms acn_total
#print axioms acn_supply
#print axioms acn_once

end FiveSeedForest
