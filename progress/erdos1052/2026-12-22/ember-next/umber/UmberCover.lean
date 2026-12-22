import UmberMultiples

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def umberCover (N b : ℕ) : Finset ℕ :=
  (umberSet N b).biUnion fun z => (umberPrimes (N/z) b).image (z*·)

theorem umber_cover (ry : UmberRough b y) (large : 1<y) (cap : y≤N) :
    y∈umberCover N b := by
  have hp := Nat.minFac_prime (show y≠1 by omega)
  have high := ry.2 _ hp (Nat.minFac_dvd y)
  obtain ⟨z,fac⟩ := Nat.minFac_dvd y
  have dv : z∣y := ⟨_,fac.trans (mul_comm _ _)⟩
  have rz := umber_down ry dv
  have le := (Nat.le_of_dvd ry.1 dv).trans cap
  have bound : y.minFac≤N/z := (Nat.le_div_iff_mul_le rz.1).mpr (fac.ge.trans cap)
  apply mem_biUnion.mpr
  refine ⟨z,umber_mem.mpr ⟨le,rz⟩,mem_image.mpr ⟨y.minFac,?_,(fac.trans (mul_comm _ _)).symm⟩⟩
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp,high⟩

theorem umber_cover_bound (cap : N≤(2^b)^5) :
    b*(umberCover N b).card≤32*N := by
  apply (Nat.mul_le_mul_left _ (card_biUnion_le (s:=umberSet N b)
    (t:=fun z => (umberPrimes (N/z) b).image (z*·)))).trans
  rw [mul_sum]
  calc
    _ ≤ ∑z∈umberSet N b,2*(N/z) := by
      apply sum_le_sum
      intro z _
      exact (Nat.mul_le_mul_left _ card_image_le).trans (umber_primes _ _)
    _ = 2*∑z∈umberSet N b,N/z := (mul_sum _ _ _).symm
    _ ≤ 2*(2^4*N) := Nat.mul_le_mul_left _ (umber_sum (j:=4) cap)
    _ = _ := by ring

#print axioms umber_cover
#print axioms umber_cover_bound

end FiveSeedForest
