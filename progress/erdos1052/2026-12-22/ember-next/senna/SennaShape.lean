import SennaSquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ ξ η : ℤ} {f : ℕ → ℤ}

theorem senna_units {X : ℤ} (odd : Odd Q) (cop : Q.Coprime P.natAbs)
    (xv : X.natAbs=2^v) (eq : α*2^w= -(P*X)) (t : ℕ) :
    ∀ p : ℕ, p.Prime → p∣Q → (¬(p:ℤ)∣P) ∧
      (¬(p:ℤ)∣P^2*2^t) ∧ (¬(p:ℤ)∣α) := by
  intro p pp pq
  have pn : ¬(p:ℤ)∣P := by
    intro hit
    have na := Int.natAbs_dvd_natAbs.mpr hit
    rw [Int.natAbs_natCast] at na
    exact pp.not_dvd_one (by rw [←cop.gcd_eq_one];exact Nat.dvd_gcd pq na)
  refine ⟨pn,larkspur_power odd pp pq pn t,?_⟩
  intro dv
  have hit := dvd_mul_of_dvd_left dv ((2:ℤ)^w)
  rw [eq,dvd_neg] at hit
  have px := ((Nat.prime_iff_prime_int.mp pp).dvd_mul.mp hit).resolve_left pn
  have na := Int.natAbs_dvd_natAbs.mpr px
  rw [Int.natAbs_natCast,xv] at na
  exact tarragon_odd odd pp pq ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
    (pp.dvd_of_dvd_pow na))

#print axioms senna_units

end FiveSeedForest
