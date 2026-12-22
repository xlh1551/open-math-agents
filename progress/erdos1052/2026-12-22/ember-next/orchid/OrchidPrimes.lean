import OrchidZero

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def orchidPrimes (M : ℕ) := (range (M+1)).filter Nat.Prime

theorem orchid_binomial (ge : 4≤m) (le : 2*m≤M) :
    2^m<M^(orchidPrimes M).card := by
  have lower : 2^m<Nat.centralBinom m := by
    have hit := Nat.four_pow_lt_mul_centralBinom m ge
    rw [show (4:ℕ)=2*2 by decide,mul_pow] at hit
    have small := Nat.lt_two_pow_self (n:=m)
    exact lt_of_mul_lt_mul_left (hit.trans_le
      (Nat.mul_le_mul_right _ small.le)) (Nat.zero_le _)
  let f := fun p : ℕ => p^(Nat.centralBinom m).factorization p
  have eq : ∏ p ∈ orchidPrimes (2*m), f p=Nat.centralBinom m := by
    unfold orchidPrimes
    apply (Finset.prod_filter_of_ne _).trans
    · exact Nat.prod_pow_factorization_centralBinom _
    intro p _ ne
    by_contra composite
    exact ne (by unfold f;rw [Nat.factorization_eq_zero_of_not_prime _ composite,pow_zero])
  have sub : orchidPrimes (2*m)⊆orchidPrimes M := by
    intro p hp
    obtain ⟨h,pr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp h;omega),pr⟩
  apply lower.trans_le
  rw [←eq]
  apply (Finset.prod_le_pow_card _ f M _).trans
  · exact Nat.pow_le_pow_right (by omega) (card_le_card sub)
  intro p _
  unfold f
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact (Nat.pow_factorization_choose_le (by omega : 0<2*m)).trans le

theorem orchid_prime_lower (large : 8≤M) :
    M<2*(Nat.log 2 M+1)*(orchidPrimes M).card := by
  have low := orchid_binomial (m:=M/2) (by omega) (by omega : 2*(M/2)≤M)
  have hi := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) M).le
    (orchidPrimes M).card
  rw [←pow_mul] at hi
  have hit := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (low.trans_le hi)
  change M/2<(Nat.log 2 M+1)*(orchidPrimes M).card at hit
  rw [mul_assoc]
  omega

#print axioms orchid_binomial
#print axioms orchid_prime_lower

end FiveSeedForest
