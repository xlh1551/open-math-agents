import SundewHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sweetpea_separator (legal : Ivy (d-1)) (dp : 0<d) (small : A<2^n)
    (eq : d+A ≡ 2^n [MOD 2^(n+1)]) : 3∣2^n-1-A := by
  have md : d-1 ≡ 2^n-1-A [MOD 2^(n+1)] := by
    apply Nat.ModEq.add_right_cancel' (1+A)
    rw [←add_assoc,Nat.sub_add_cancel dp,show 2^n-1-A+(1+A)=2^n by omega]
    exact eq
  exact spirea_isolate legal md (by rw [pow_succ];omega)

theorem sweetpea_low (legal : Ivy (d-1)) (dp : 0<d) (small : A<2^w)
    (dv : 2^w∣d+A) : A%3=0 ∨ A%3=1 := by
  obtain ⟨n,b,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : d+A≠0)
  have le : w≤n := by
    by_contra! lt
    have hit := (pow_dvd_pow 2 (show n+1≤w by omega)).trans dv
    rw [pow_succ,eq] at hit
    have := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^n) hit
    have := Nat.odd_iff.mp odd
    omega
  have md : d+A ≡ 2^n [MOD 2^(n+1)] := by
    rw [eq,pow_succ]
    simpa only [mul_one] using (show b ≡ 1 [MOD 2] from Nat.odd_iff.mp odd).mul_left' (2^n)
  have lt := small.trans_le (Nat.pow_le_pow_right (by decide) le)
  have div := sweetpea_separator legal dp lt md
  have nd : ¬3∣2^n := fun hit => (by decide : ¬3∣(2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow hit)
  omega

#print axioms sweetpea_separator
#print axioms sweetpea_low

end FiveSeedForest
