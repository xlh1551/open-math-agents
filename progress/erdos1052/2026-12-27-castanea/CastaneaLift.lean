import CastaneaPrimes

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s a v p q : ℕ} {S : Finset ℕ}

theorem cst_even (D : Data n S) (sm : s ∈ S) : 2 ∣ n.factorization s :=
  Nat.dvd_of_mod_eq_zero (FiveNoFive.all_repeated_even D sm)

-- Generalize the shift lift in CarnelianLayers to all five bases.
theorem cst_lift (lower : a ∣ n.factorization s)
    (hit : v ∣ s^a+1) (avoid : ¬ v ∣ crdPower n s+1) :
    2*a ∣ n.factorization s := by
  obtain ⟨u, eq⟩ := lower
  by_cases d : 2 ∣ u
  · obtain ⟨w, hw⟩ := d
    exact ⟨w, by rw [eq, hw]; ring⟩
  have odd : Odd u := Nat.odd_iff.mpr (by omega)
  have lift := odd.nat_add_dvd_pow_add_pow (s^a) 1
  rw [one_pow] at lift
  exfalso
  apply avoid
  rw [crdPower, eq, pow_mul]
  exact hit.trans lift

-- The two ways for the prime 7 to receive a second factor.
theorem cst_square (D : Data n S) (first : s ∈ crdOutside n S)
    (pr : p.Prime) (big : 79 < p) (sq : 49 ∣ p+1) :
    ¬ p ∣ crdPower n s+1 := by
  intro hit
  have pm := (cne_jump D first pr big hit).1
  have out : outside p := by
    change p ∉ ({11,17,19,41,53,79} : Finset ℕ)
    simp only [mem_insert, mem_singleton]
    omega
  exact blocked_square D pr (by omega) out (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp pm).1)
    (by norm_num : Nat.Prime 7) (by decide) (by decide) sq

theorem cst_fork (D : Data n S) (first : s ∈ crdOutside n S)
    (pr : p.Prime) (big : 79 < p) (qr : q.Prime) (ne : q ≠ 2) (out : outside q)
    (div : q ∣ p+1) (diff : p ≠ q) (l : 7 ∣ p+1) (r : 7 ∣ q+1) :
    ¬ p ∣ crdPower n s+1 := by
  intro hit
  have pm := (cne_jump D first pr big hit).1
  have pn := Nat.dvd_of_mem_primeFactors (mem_sdiff.mp pm).1
  have op : outside p := by
    change p ∉ ({11,17,19,41,53,79} : Finset ℕ)
    simp only [mem_insert, mem_singleton]
    omega
  have qn := ordinary_successor D pr (by omega) (outside_actual D op) pn qr ne div
  exact fork_blocked D pr (by omega) op pn qr ne out qn diff
    (by norm_num : Nat.Prime 7) (by decide) (by decide) l r

theorem cst_769 (D : Data n S) (first : s ∈ crdOutside n S) :
    ¬ 769 ∣ crdPower n s+1 := by
  intro hit
  obtain ⟨pm, x⟩ := cne_jump D first (by norm_num : Nat.Prime 769) (by decide) hit
  exact cne_avoid D pm (v:=5) (by decide) (by decide) (by rw [x]; decide)

#print axioms cst_even
#print axioms cst_lift
#print axioms cst_square
#print axioms cst_fork
#print axioms cst_769

end FiveSeedForest
