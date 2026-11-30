import FivePowerGapCriterion
import FivePowerGap160627All
import FiveBinaryTrialBound
import FiveBinaryFold160627Complete
namespace FiveBinaryFold160627
open Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 200000

private theorem exponent_cap (r e : ℕ) (rp : r.Prime) (pos : 0<e) (eq : r^e=candidate) : e≤5538 := by
  have high:=all_primes_large rp (eq ▸ dvd_pow_self r pos.ne')
  have base : (2:ℕ)^29≤r := (by decide : 2^29≤1000000000).trans high.le
  have pow : 2^(29*e)≤candidate := by rw [pow_mul,←eq];exact Nat.pow_le_pow_left base e
  have bound : 2^(29*e)<2^160627 := pow.trans_lt size_bound
  by_contra! too_large
  have le : 160627≤29*e := by omega
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<2) le)) bound

theorem absolute_pair : ∃r s : ℕ,r.Prime ∧ s.Prime ∧ r≠s ∧ 1000000000<r ∧ 1000000000<s ∧
    r∣candidate ∧ s∣candidate := by
  have gap (k : ℕ) (lo : 2≤k) (hi : k≤5538) : FivePowerGap.certified candidate k := by
    have h:=all_gaps ⟨k-2,by omega⟩
    simpa only [show 2+(k-2)=k by omega] using h
  have np:=FivePowerGap.no_prime_power composite exponent_cap gap
  have pair:=(Nat.not_isPrimePow_iff_nontrivial_of_two_le small_bases.2.2).mp np
  obtain ⟨r,rm,s,sm,ne⟩:=pair
  obtain ⟨rp,rd,_⟩:=Nat.mem_primeFactors.mp rm
  obtain ⟨sp,sd,_⟩:=Nat.mem_primeFactors.mp sm
  exact ⟨r,s,rp,sp,ne,all_primes_large rp rd,all_primes_large sp sd,rd,sd⟩
end FiveBinaryFold160627
#print axioms FiveBinaryFold160627.absolute_pair
