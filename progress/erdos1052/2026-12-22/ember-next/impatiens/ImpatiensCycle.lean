import ImpatiensShift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem imp_cycle (n : ℕ) :
    (n%2=0 → 2^n ≡ 1 [MOD 3]) ∧
    (n%4=0 → 2^n ≡ 1 [MOD 15]) ∧
    (n%2=1 → 2^n+1 ≡ 0 [MOD 3]) ∧
    (n%4=2 → 2^n+1 ≡ 0 [MOD 5]) := by
  have a : 2^(2*(n/2)) ≡ 1 [MOD 3] := by
    rw [pow_mul]
    simpa only [one_pow] using (show 2^2 ≡ 1 [MOD 3] by decide).pow (n/2)
  have b : 2^(4*(n/4)) ≡ 1 [MOD 15] := by
    rw [pow_mul]
    simpa only [one_pow] using (show 2^4 ≡ 1 [MOD 15] by decide).pow (n/4)
  refine ⟨fun h => by rwa [show 2*(n/2)=n by omega] at a,
    fun h => by rwa [show 4*(n/4)=n by omega] at b,?_,?_⟩
  · intro h
    have v := ((a.mul_right 2).add_right 1).trans (show 1*2+1 ≡ 0 [MOD 3] by decide)
    rwa [←pow_succ,show 2*(n/2)+1=n by omega] at v
  intro h
  have v := (((b.of_dvd (show 5∣15 by decide)).mul_right (2^2)).add_right 1).trans
    (show 1*2^2+1 ≡ 0 [MOD 5] by decide)
  rwa [←pow_add,show 4*(n/4)+2=n by omega] at v

theorem imp_phase (odd : Odd r) :
    (A%2=1 → (p/2*(r+A))%2=0) ∧
    (p%8=1 → (p/2*(r+A))%4=0) ∧
    (A%2=0 → p%8=3 → (p/2*(r+A))%2=1) ∧
    (A%2=0 → p%8=5 → (p/2*(r+A))%4=2) := by
  have orr := Nat.odd_iff.mp odd
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    rw [Nat.mul_mod,show (r+A)%2=0 by omega,mul_zero,Nat.zero_mod]
  · intro h
    rw [Nat.mul_mod,show (p/2)%4=0 by omega,zero_mul,Nat.zero_mod]
  · intro h h'
    rw [Nat.mul_mod,show (p/2)%2=1 by omega,show (r+A)%2=1 by omega]
  intro h h'
  rw [Nat.mul_mod,show (p/2)%4=2 by omega]
  rcases (show (r+A)%4=1 ∨ (r+A)%4=3 by omega) with v|v <;> rw [v]

#print axioms imp_cycle
#print axioms imp_phase

end FiveSeedForest
