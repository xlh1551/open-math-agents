import ValerianPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem valerian_below (B b : ℕ) :
    ∃ a₀ : ℕ, ∀ (a e d A c : ℕ), a₀≤a → PoppyBad e d → e.Prime →
      1≤A → A≤B → 1≤c → c≤B → e+c=A*2^a →
      2*bayWidth d+Nat.log 2 e+b≤e := by
  obtain ⟨K,uniform⟩ := valerian_uniform B b
  refine ⟨8*(B*2^(b+1)+3)+B+b+6*K+4,?_⟩
  intro a e d A c high bad ep ap am cp cm form
  exact valerian_fail bad ep cp cm ap am form uniform high

theorem valerian_above (bad : PoppyBad e d) (ep : e.Prime)
    (amp : 1≤A) (am : A≤B) (left : A*2^a≤e) (right : e≤A*2^a+B)
    (big : B+1≤a) (large : 2^((5*(b+B)+472)/18)≤a) :
    2*bayWidth d+Nat.log 2 e+b≤e := by
  have low := (Nat.le_mul_of_pos_left (2^a) amp).trans left
  have lo := Nat.le_log_of_pow_le (by decide : 1<2) low
  have small := Nat.lt_two_pow_self (n:=B)
  have hi : e<2^(a+B) := by
    have := Nat.mul_le_mul_right (2^a) (show A+1≤2^B by omega)
    rw [Nat.succ_mul] at this
    have := Nat.lt_two_pow_self (n:=a)
    rw [pow_add,mul_comm]
    omega
  have cap := Nat.log_lt_of_lt_pow ep.ne_zero hi
  let w := (Nat.log 2 e+1)/2
  have dv : 2^w∣A*2^a := dvd_mul_of_dvd_right (pow_dvd_pow 2 (by unfold w;omega)) A
  have md : e-A*2^a ≡ e [MOD 2^w] := by
    apply (Nat.modEq_iff_dvd' (Nat.sub_le _ _)).mpr
    rwa [Nat.sub_sub_self left]
  have rem : e%2^w≤2^B := by
    unfold Nat.ModEq at md
    rw [←md]
    exact (Nat.mod_le _ _).trans (by omega)
  have step := quinoa_half bad ep rem
  dsimp only at step
  have := Nat.le_log_of_pow_le (by decide : 1<2) (large.trans lo)
  omega

#print axioms valerian_below
#print axioms valerian_above

end FiveSeedForest
