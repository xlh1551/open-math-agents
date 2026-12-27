import CarnelianLayers

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s q m a v : ℕ} {S : Finset ℕ}

-- The shifts and divisors are those used in FiveNoFiveLevels1,
-- FiveNoFiveNewLevels and FiveNoFiveExtraLevels.
theorem cne_bridge (D : Data n S) (four : 4 ∣ n.factorization 11) :
    512 ∣ n.factorization 11 := by
  have first : 11 ∈ crdOutside n S := crd_cover D
    (by rcases D.shape with e|e <;> rw [e] <;> decide)
  obtain ⟨low, mid, top⟩ := cne_chain D first
  have h8 : 8 ∣ n.factorization 11 := cne_lift four (by decide : 7321 ∣ 11^4+1) low
  have h16 : 16 ∣ n.factorization 11 := cne_lift h8 (by decide : 6304673 ∣ 11^8+1)
    (cne_avoid D first (by decide) (by decide))
  have h32 : 32 ∣ n.factorization 11 := cne_lift h16 (by decide : 51329 ∣ 11^16+1)
    (cne_avoid D first (by decide) (by decide))
  have h64 : 64 ∣ n.factorization 11 := cne_lift h32 (by decide : 257 ∣ 11^32+1)
    (cne_avoid D first (by decide) (by decide))
  have h128 : 128 ∣ n.factorization 11 :=
    cne_lift h64 (by decide : 316955440822738177 ∣ 11^64+1) mid
  have h256 : 256 ∣ n.factorization 11 := cne_lift h128 (by decide : 15361 ∣ 11^128+1) top
  exact cne_lift h256 (by decide : 15190529 ∣ 11^256+1)
    (cne_avoid D first (by decide) (by decide))

theorem cne_extra (D : Data n S) (four : 4 ∣ n.factorization 11) :
    2048 ∣ n.factorization 11 := by
  have first : 11 ∈ crdOutside n S := crd_cover D
    (by rcases D.shape with e|e <;> rw [e] <;> decide)
  have h1024 : 1024 ∣ n.factorization 11 := cne_lift (cne_bridge D four)
    (by decide : 1578535964835518545627495431146947018052208210150401 ∣ 11^512+1)
    (cne_avoid D first (by decide) (by decide))
  exact cne_lift h1024 (by decide : 42237203863381694192672035203997697 ∣ 11^1024+1)
    (cne_avoid D first (by decide) (by decide))

theorem cne_all (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 3)
    (high : ∀ s ∈ S.erase 11, 256 ∣ n.factorization s) :
    ∀ s ∈ S, 256 ∣ n.factorization s ∧ 2^1024 ≤ crdPower n s := by
  intro s sm
  by_cases eq : s = 11
  · subst s
    have dv := cne_bridge D (ctn_complete D large cost high)
    have pm := (mem_sdiff.mp (crd_cover D sm)).1
    have pos := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd
      D.perfect.2.ne' (Nat.dvd_of_mem_primeFactors pm)
    refine ⟨(by decide : 256 ∣ 512).trans dv, ?_⟩
    rw [show (1024:ℕ)=2*512 by decide, pow_mul]
    exact (Nat.pow_le_pow_left (by decide : 2^2 ≤ 11) 512).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_dvd pos dv))
  have hit : s ∈ S.erase 11 := mem_erase.mpr ⟨eq, sm⟩
  exact ⟨high s hit, crs_height D hit (high s hit)⟩

#print axioms cne_bridge
#print axioms cne_extra
#print axioms cne_all

end FiveSeedForest
