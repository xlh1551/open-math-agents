import Tanacetum53Complete
import ArnicaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

/-- The descended prime index has the form 6i+1 and divides r-1.
The only keys surviving those tests fail the final power test. -/
theorem teu_keys : ∀ r ∈ lotKeys, r % 8 = 3 →
    ∀ i ∈ List.range (r / 6 + 1), 13 ≤ 6*i+1 → 6*i+1 ∣ r-1 → ¬r ∣ 2^(6*i+1)+1 := by
  decide +kernel

theorem teu_absent {r t : ℕ} (pr : r.Prime) (big : 13 ≤ t) (res : t % 6 = 1)
    (small : 2*t < r) (ord : orderOf (-2 : ZMod r) = t)
    (rem : r % 8 = 3) (hit : r ∣ 2^t+1) : r ∉ lotKeys := by
  let : Fact r.Prime := ⟨pr⟩
  have nz : (-2 : ZMod r) ≠ 0 := by
    intro h
    have zero : ((2 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination -h
    have := (ZMod.natCast_eq_zero_iff _ _).mp zero
    have := Nat.le_of_dvd (by decide : 0 < 2) this
    omega
  have div : t ∣ r-1 := ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  intro key
  have bound := teu_keys r key rem (t/6) (List.mem_range.mpr (by omega))
  rw [show 6*(t/6)+1 = t by omega] at bound
  exact bound big div hit

#print axioms teu_keys
#print axioms teu_absent

end FiveSeedForest
