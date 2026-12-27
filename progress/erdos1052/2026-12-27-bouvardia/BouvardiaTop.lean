import BouvardiaDescent

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n c p t x : ℕ} {S : Finset ℕ}

theorem bov_inside (seed : ArnSeed n S p) :
    arnForest n S p⊆sourceForest n S 2 := by
  unfold sourceForest
  rw [canopy_seed]
  intro q m
  obtain ⟨qm,r,rm,rd,path⟩ := mem_filter.mp m
  have rp := Nat.prime_of_mem_primeFactors (mem_filter.mp rm).1
  have parent := seed.base.inside r rp (rd.trans (arn_factor seed.odd))
  obtain ⟨_,u,um,ud,prior⟩ := mem_filter.mp parent
  exact mem_filter.mpr ⟨qm,u,um,ud,prior.trans path⟩

theorem bov_finish (D : Data n S) (seed : ArnSeed n S c) (big : 13≤t)
    (dv : t∣c) (high : ∀ q : ℕ,q.Prime → q∣c → q≤t)
    (paid : bovU n S p≤bovU n S t) (xp : 2≤x) (size : t^2≤p^x)
    (six : (x+2)^6≤4^6*2^(bovU n S t-bovU n S p)) :
    ∃ a : ℕ,2≤a ∧ c^2≤p^a ∧ a^6≤64*4^6*2^(bovU n S c-bovU n S p) := by
  obtain ⟨k,kp,step,price⟩ := bov_top D seed big dv high
  have room : bovU n S t-bovU n S p+2*(k-1)≤bovU n S c-bovU n S p := by omega
  refine ⟨x*k,xp.trans (Nat.le_mul_of_pos_right _ kp),?_,?_⟩
  · calc
      _ ≤ (t^k)^2 := Nat.pow_le_pow_left step _
      _ = (t^2)^k := by rw [←pow_mul,←pow_mul,mul_comm k 2]
      _ ≤ (p^x)^k := Nat.pow_le_pow_left size _
      _ = _ := (pow_mul p x k).symm
  have lim := (Nat.pow_le_pow_left (show x≤x+2 by omega) 6).trans six
  calc
    (x*k)^6 = x^6*k^6 := mul_pow _ _ _
    _ ≤ (4^6*2^(bovU n S t-bovU n S p))*(64*2^(2*(k-1))) :=
      Nat.mul_le_mul lim (bov_outer k)
    _ = 64*4^6*2^(bovU n S t-bovU n S p+2*(k-1)) := by
      rw [pow_add 2 (bovU n S t-bovU n S p) (2*(k-1))]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) room)

#print axioms bov_inside
#print axioms bov_finish

end FiveSeedForest
