import ImpatiensJump

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def ImpSign (k : ℕ) (R : ℤ) (F G : ℕ) : Prop :=
  (R=2^k ∧ F=1 ∧ G=18) ∨ (R=-(2^k) ∧ F=4 ∧ G=27)

variable {R : ℤ}

theorem imp_dyad (sig : ImpSign k R F G) (kp : 1≤k) :
    R.natAbs=2^k ∧ (2:ℤ)∣R ∧ 0<F ∧ 0<G := by
  have dv : (2:ℤ)∣2^k := dvd_pow_self _ (by omega : k≠0)
  rcases sig with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp [Int.natAbs_pow,dv]

theorem imp_low_estimate (sig : ImpSign k R F G) (time : u=2*t+1)
    (jump : (8:ℤ)*(↑(c*p):ℤ)<1+2*(2^t-R)^2) :
    8*c*p≤F*2^max u (2*k+1) := by
  let v := max u (2*k+1)
  have ht : (2:ℤ)*(2^t)^2≤2^v := by
    rw [←pow_mul,←pow_succ',mul_comm t 2,←time]
    exact pow_le_pow_right₀ (by decide) (le_max_left _ _)
  have hk : (2:ℤ)*(2^k)^2≤2^v := by
    rw [←pow_mul,←pow_succ',mul_comm k 2]
    exact pow_le_pow_right₀ (by decide) (le_max_right _ _)
  have line : (8:ℤ)*(↑(c*p):ℤ)≤2*(2^t-R)^2 := by omega
  rw [mul_assoc]
  suffices 2*((2:ℤ)^t-R)^2≤F*2^v by exact_mod_cast line.trans this
  rcases sig with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · push_cast
    rcases le_total ((2:ℤ)^t) (2^k) with le|le
    · nlinarith only [hk,mul_le_mul_of_nonneg_left le (by positivity : (0:ℤ)≤2^t),
        show (0:ℤ)≤2^t*2^k by positivity]
    nlinarith only [ht,mul_le_mul_of_nonneg_left le (by positivity : (0:ℤ)≤2^k),
      show (0:ℤ)≤2^k*2^t by positivity]
  push_cast
  nlinarith only [ht,hk,sq_nonneg ((2:ℤ)^t-2^k)]

#print axioms imp_dyad
#print axioms imp_low_estimate

end FiveSeedForest
