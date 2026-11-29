import OddBinaryIndexArithmetic0
import OddBinaryIndexArithmetic16
import OddBinaryIndexArithmetic32
import OddBinaryIndexArithmetic48
import OddBinaryIndexArithmetic64
import OddBinaryIndexArithmetic80
import OddBinaryIndexArithmetic96
import OddBinaryIndexArithmetic112
import OddBinaryIndexArithmetic128
import OddBinaryIndexArithmetic144
import OddBinaryIndexArithmetic160
import OddBinaryIndexArithmetic176
import OddBinaryIndexArithmetic192
import OddBinaryIndexArithmetic208
import OddBinaryIndexArithmetic224
import OddBinaryIndexArithmetic240
namespace OddBinaryIndices
private theorem cover : Span 0 250 := (splice 0 112 250 (splice 0 48 112 (splice 0 16 48 span0 (splice 16 32 48 span16 span32)) (splice 48 80 112 (splice 48 64 80 span48 span64) (splice 80 96 112 span80 span96))) (splice 112 176 250 (splice 112 144 176 (splice 112 128 144 span112 span128) (splice 144 160 176 span144 span160)) (splice 176 208 250 (splice 176 192 208 span176 span192) (splice 208 224 250 span208 (splice 224 240 250 span224 span240)))))
theorem odd_prime_lower_bound {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q : ℕ, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=5) (mo : Odd (padicValNat 2 n))
    (pp : p.Prime) (pm : p∣padicValNat 2 n) : 1500<p := by
  by_contra! small
  have one := all_one_mod_six h hs mo pm
  have eq : 6*(p/6)+1=p := by omega
  have bad := cover (p/6) (Nat.zero_le _) (by omega)
  change ∀ S : Finset ℕ, (6*(p/6)+1).Prime → Rules (6*(p/6)+1) S → False at bad
  rw [eq] at bad
  exact bad _ pp (rules h hs mo pm)

theorem odd_exponent_lower_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q : ℕ, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=5) (mo : Odd (padicValNat 2 n)) :
    1500<padicValNat 2 n := by
  have big := binary_exponent_ne_one h hs mo
  obtain ⟨p,pp,pm⟩ := Nat.exists_prime_and_dvd (by omega : padicValNat 2 n≠1)
  exact (odd_prime_lower_bound h hs mo pp pm).trans_le (Nat.le_of_dvd (by omega) pm)
end OddBinaryIndices
