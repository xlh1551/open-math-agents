import HibiscusAll

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_residue (low : 3≤h) (odd : Odd h) (hp : Nat.Prime h)
    (p1 : (2*2^h-3).Prime) (p2 : (4*2^h-7).Prime) :
    7≤h ∧ (h%20=1 ∨ h%20=9 ∨ h%20=13) := by
  have parity := Nat.odd_iff.mp odd
  have big : 7≤h := by
    by_contra! small
    rcases (show h=3 ∨ h=5 by omega) with rfl|rfl
    · exact (by decide : ¬Nat.Prime (4*2^3-7)) p2
    exact (by decide : ¬Nat.Prime (4*2^5-7)) p2
  have phase := gardenia_phase big odd p2
  have five : ¬5∣h := by
    intro dv
    have := hp.eq_one_or_self_of_dvd 5 dv
    omega
  have avoid : h%10≠7 := by
    intro bad
    have eq : (2:ℕ)^h ≡ 7 [MOD 11] := by
      calc
        _ = 2^(7+10*(h/10)) := by rw [show 7+10*(h/10)=h by omega]
        _ ≡ 2^7 [MOD 11] := by
          rw [pow_add,pow_mul]
          simpa only [one_pow,mul_one] using
            (((by decide : (2:ℕ)^10 ≡ 1 [MOD 11]).pow (h/10)).mul_left (2^7))
        _ ≡ 7 [MOD 11] := by decide
    change 2^h%11=7%11 at eq
    have := Nat.pow_le_pow_right (by decide : 0<2) big
    have := p1.eq_one_or_self_of_dvd 11 (by omega)
    omega
  omega

#print axioms hibiscus_residue

end FiveSeedForest
