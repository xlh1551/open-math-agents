import CarnelianPrimes

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s q m a v : ℕ} {S : Finset ℕ}

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

-- For an odd quotient the lower shift divides the full shift.
theorem cne_lift (lower : a ∣ n.factorization 11)
    (hit : v ∣ 11^a+1) (avoid : ¬ v ∣ crdPower n 11+1) :
    2*a ∣ n.factorization 11 := by
  obtain ⟨u, eq⟩ := lower
  by_cases d : 2 ∣ u
  · obtain ⟨w, hw⟩ := d
    exact ⟨w, by rw [eq, hw]; ring⟩
  have odd : Odd u := Nat.odd_iff.mpr (by omega)
  have lift := odd.nat_add_dvd_pow_add_pow (11^a) 1
  rw [one_pow] at lift
  exfalso
  apply avoid
  rw [crdPower, eq, pow_mul]
  exact hit.trans lift

-- Adapt the residue test of FiveNoFiveExtraLevels to the outside set.
theorem cne_avoid (D : Data n S) (pm : s ∈ crdOutside n S)
    (cop : Nat.Coprime v (2*11*17*19*41*53*79)) (res : v%3 = 2) :
    ¬ v ∣ crdPower n s+1 := by
  intro hit
  obtain ⟨q, pr, dv, mod⟩ := exists_prime_mod3 v res
  have nc : ¬ q ∣ 2*11*17*19*41*53*79 := fun h =>
    pr.not_dvd_one (cop ▸ Nat.dvd_gcd dv h)
  have ne : q ≠ 2 := by rintro rfl; exact nc (by decide)
  have out : q ∉ S := by
    intro qm
    rcases D.shape with e|e <;> rw [e] at qm <;>
      simp only [mem_insert, mem_singleton] at qm <;>
      rcases qm with rfl|rfl|rfl|rfl|rfl <;> exact nc (by decide)
  have mem := ctn_force D pr ne pm (dv.trans hit)
  have := (crl_plain D mem out).2.2
  omega

theorem cne_jump (D : Data n S) (pm : s ∈ crdOutside n S)
    (pr : q.Prime) (big : 79 < q) (hit : q ∣ crdPower n s+1) :
    q ∈ crdOutside n S ∧ crdPower n q = q := by
  have out : q ∉ S := by
    intro m
    rcases D.shape with e|e <;> rw [e] at m <;>
      simp only [mem_insert, mem_singleton] at m <;> omega
  have mem := ctn_force D pr (by omega) pm hit
  exact ⟨mem, (crl_plain D mem out).1⟩

-- The three short chains from the level obstructions in
-- FiveNoFiveLevels1 and FiveNoFiveNewLevels.
theorem cne_chain (D : Data n S) (first : 11 ∈ crdOutside n S) :
    (¬ 7321 ∣ crdPower n 11+1) ∧ (¬ 316955440822738177 ∣ crdPower n 11+1) ∧
    (¬ 15361 ∣ crdPower n 11+1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hit
    obtain ⟨a, x⟩ := cne_jump D first (by norm_num : Nat.Prime 7321) (by decide) hit
    obtain ⟨b, y⟩ := cne_jump D a cne_prime523 (by decide) (by rw [x]; decide)
    exact cne_avoid D b (v:=131) (by decide) (by decide) (by rw [y]; decide)
  · intro hit
    obtain ⟨a, x⟩ := cne_jump D first cne_prime316955440822738177 (by decide) hit
    exact cne_avoid D a (v:=251) (by decide) (by decide) (by rw [x]; decide)
  intro hit
  obtain ⟨a, x⟩ := cne_jump D first (by norm_num : Nat.Prime 15361) (by decide) hit
  obtain ⟨b, y⟩ := cne_jump D a (by norm_num : Nat.Prime 7681) (by decide) (by rw [x]; decide)
  exact cne_avoid D b (v:=23) (by decide) (by decide) (by rw [y]; decide)

#print axioms cne_lift
#print axioms cne_avoid
#print axioms cne_jump
#print axioms cne_chain

end FiveSeedForest
