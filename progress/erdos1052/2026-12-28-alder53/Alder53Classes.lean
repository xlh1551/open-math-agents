import Ajuga53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 20000

/-- When taking a shift of cost i would leave only roots, these are
the right side and the coefficient of a linear congruence for its odd
part. The coefficient uses a nonnegative representative modulo 1536. -/
def aldRight (j h i x : ℕ) := 2^(j-i-(h-1))*x

def aldCoeff (j h i x y : ℕ) :=
  2^i*aldRight j h i x + (1536 - (acrM*(y/2^(55-j)))%1536)

variable {n L j h k i p w x y a b c v z : ℕ} {S Y : Finset ℕ} {J : List ℕ}

theorem ald_normalize (fit : i ≤ j) (cap : j ≤ 55)
    (dyadic : 2^(55-j) ∣ y) (shift : p+1 = 2^i*w) :
    2^(55-(j-i)) ∣ y*(p+1) ∧
      acrM*(y*(p+1)/2^(55-(j-i))) = acrM*(y/2^(55-j))*w := by
  have eq : y*(p+1) = 2^(55-(j-i))*((y/2^(55-j))*w) := by
    calc
      _ = (2^(55-j)*(y/2^(55-j)))*(2^i*w) := by rw [Nat.mul_div_cancel' dyadic, shift]
      _ = _ := by rw [show 55-(j-i) = 55-j+i by omega, pow_add]; ring
  refine ⟨⟨_, eq⟩, ?_⟩
  rw [eq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), mul_assoc]

theorem ald_linear (shift : p+1 = 2^i*w) (hit : Nat.ModEq 1536 (a*w) (b*p)) :
    Nat.ModEq 1536 ((2^i*b + (1536-a%1536))*w) b := by
  let d := 1536-a%1536
  have zero : Nat.ModEq 1536 (a+d) 0 := by unfold d Nat.ModEq; omega
  calc
    _ = b*(p+1)+d*w := by rw [shift]; unfold d; ring
    _ = b*p+(d*w+b) := by ring
    _ ≡ a*w+(d*w+b) [MOD 1536] := hit.symm.add_right _
    _ = (a+d)*w+b := by ring
    _ ≡ 0*w+b [MOD 1536] := (zero.mul_right w).add_right b
    _ = b := by rw [zero_mul, zero_add]

/-- At most one remaining prime need not be a root. A shift passing
the necessary root test has cost one and odd part one modulo 1536.
Otherwise the child state has as many guaranteed roots as primes,
so its normalized balance gives the other possible congruence. -/
theorem ald_classes (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (pos : 0 < h) (gap : h ≤ k+1) (one : 1 ≤ i) (fit : i ≤ j) (cap : j ≤ 55)
    (dyadic : 2^(55-j) ∣ y) (shift : p+1 = 2^i*w)
    (child : ord53State n S Y L (j-i) (h-1) (ord53Next k p) (x*p) (y*(p+1)) J) :
    (i = 1 ∧ w%1536 = 1) ∨
      (h = k+1 ∧ Nat.ModEq 1536 (aldCoeff j h i x y*w) (aldRight j h i x)) := by
  by_cases eligible : 2^24 < p ∧ p%3072 = 1
  · have stride := eligible.2
    have eq : i = 1 := by
      by_contra no
      have four : 2^2 ∣ p+1 := by
        rw [shift]
        exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
      omega
    rw [eq, pow_one] at shift
    exact Or.inl ⟨eq, by omega⟩
  rw [ord53Next, if_neg eligible] at child
  obtain ⟨enough, _, same⟩ := aju_residue D large cost at60 child
  obtain ⟨dv, normalized⟩ := ald_normalize fit cap dyadic shift
  have hit := same (by omega) dv
  rw [normalized, ←mul_assoc] at hit
  exact Or.inr ⟨by omega, ald_linear shift hit⟩

/-- An inexpensive proposed inverse. The caller checks its product
before using the resulting table index. -/
def aldInv (c : ℕ) := (c%1536)^127%1536

theorem ald_bucket (split : w = v*z) (hit : Nat.ModEq 1536 (c*w) b)
    (check : aldInv (c*v)*(c*v)%1536 = 1) : z%1536 = (aldInv (c*v)*b)%1536 := by
  have inv : Nat.ModEq 1536 (aldInv (c*v)*(c*v)) 1 := check
  have start := inv.symm.mul_right z
  rw [one_mul, mul_assoc, mul_assoc c v, ←split] at start
  exact start.trans (hit.mul_left _)

#print axioms ald_normalize
#print axioms ald_linear
#print axioms ald_classes
#print axioms ald_bucket

end FiveSeedForest
