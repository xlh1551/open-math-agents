import AdonisHeight

-- The general order and primality proofs are adapted from LotusPrime.

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem agp_order (pp : p.Prime) (gt : 2<p) (dv : p∣n) (big : 2<n)
    (md : a^(u*2^r) ≡ n-1 [MOD n]) : 2^(r+1)∣p-1 := by
  let : Fact p.Prime := ⟨pp⟩
  let x : ZMod p := (a:ZMod p)^u
  have eq : x^(2^r) = -1 := by
    have cast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (md.of_dvd dv)
    rw [Nat.cast_pow,Nat.cast_sub (by omega : 1≤n),Nat.cast_one,
      (ZMod.natCast_eq_zero_iff _ _).mpr dv,zero_sub,pow_mul] at cast
    exact cast
  have ne : x≠0 := by
    intro zero
    rw [zero,zero_pow (by positivity : 2^r≠0)] at eq
    simp at eq
  have neq : x^(2^r)≠1 := by
    intro h
    have bad : (↑(2:ℕ):ZMod p)=0 := by push_cast;linear_combination eq-h
    have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff _ _).mp bad)
    omega
  have top : x^(2^(r+1))=1 := by rw [pow_succ,pow_mul,eq];simp
  have ord := orderOf_eq_prime_pow neq top
  rw [←ord]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ne)

theorem agp_prime (odd : n%2=1) (big : 2<n) (bound : n<(2^(r+1))^2)
    (md : a^(u*2^r) ≡ n-1 [MOD n]) : n.Prime := by
  by_contra bad
  have pp := Nat.minFac_prime (by omega : n≠1)
  have dv := Nat.minFac_dvd n
  have gt : 2<n.minFac := by
    have := pp.two_le
    by_contra! h
    rw [show n.minFac=2 by omega] at dv
    omega
  have le := Nat.le_of_dvd (by omega : 0<n.minFac-1) (agp_order pp gt dv big md)
  have small := Nat.minFac_sq_le_self (by omega : 0<n) bad
  have lt := Nat.pow_le_pow_left (by omega : 2^(r+1)≤n.minFac) 2
  nlinarith

#print axioms agp_order
#print axioms agp_prime

end FiveSeedForest
