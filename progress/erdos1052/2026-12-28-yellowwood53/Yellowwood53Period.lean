import Yarrow53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {a q d b t : ℕ}

/-- An odd power d reduces the test at q to a short cycle for
the residue b of 17^(512 d). A hit forces a specific residue
class for the multiplier of 512. -/
theorem yyw_period (odd : Odd d) (eq : 17^(512*d) ≡ b [MOD q])
    (per : b^(2*t) ≡ 1 [MOD q]) (tp : 0 < t)
    (test : ∀ i ∈ List.range (2*t), q ∣ b^i+1 → i = t)
    (hit : q ∣ 17^(512*a)+1) : ∃ u : ℕ, Odd u ∧ 512*a = 512*t*u := by
  have lift := odd.nat_add_dvd_pow_add_pow (17^(512*a)) 1
  rw [←pow_mul, one_pow, show 512*a*d = 512*d*a by ring] at lift
  have hd := hit.trans lift
  rw [pow_mul 17 (512*d)] at hd
  have bd := ((eq.pow a).add_right 1).dvd_iff (dvd_refl q)
  have both := bd.mp hd
  have step := ((per.pow (a/(2*t))).mul_right (b^(a%(2*t)))).add_right 1
  rw [←pow_mul, ←pow_add, Nat.div_add_mod, one_pow, one_mul] at step
  have rem := test (a%(2*t)) (List.mem_range.mpr (Nat.mod_lt _ (by positivity)))
    ((step.dvd_iff (dvd_refl q)).mp both)
  refine ⟨2*(a/(2*t))+1, ⟨a/(2*t), rfl⟩, ?_⟩
  have decomp := Nat.div_add_mod a (2*t)
  rw [rem] at decomp
  calc
    _ = 512 * (2*t*(a/(2*t)) + t) := congrArg (512*·) decomp.symm
    _ = _ := by ring

/-- The residue class forces another whole shifted power. -/
theorem yyw_transfer {F : ℕ} (dv : 512 ∣ a)
    (step : ∀ k : ℕ, q ∣ 17^(512*k)+1 → ∃ u : ℕ, Odd u ∧ 512*k = 512*t*u)
    (forced : F ∣ 17^(512*t)+1)
    (hit : q ∣ 17^a+1) : F ∣ 17^a+1 := by
  obtain ⟨k, rfl⟩ := dv
  obtain ⟨u, odd, eq⟩ := step k hit
  have lift := odd.nat_add_dvd_pow_add_pow (17^(512*t)) 1
  rw [←pow_mul, one_pow, ←eq] at lift
  exact forced.trans lift

#print axioms yyw_period
#print axioms yyw_transfer

end FiveSeedForest
