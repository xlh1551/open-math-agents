import TamariskPhase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem thistle_strip (legal : Ivy z) (eq : z=2^l*b) : Ivy b := by
  induction l generalizing z with
  | zero => simpa [eq] using legal
  | succ l ih =>
    rw [pow_succ',mul_assoc] at eq
    exact ih (yucca_even legal (by omega)) (by omega)

theorem thistle_odd (legal : Ivy z) (odd : Odd z) : z%16=15 := by
  have := Nat.odd_iff.mp odd
  rcases yucca_split legal with ⟨t,eq,_⟩|⟨t,eq,_⟩ <;> omega

theorem thistle_read (legal : Ivy x) (eq : x ≡ 2^i*R [MOD 2^i*k]) :
    ∃ b, Ivy b ∧ x=2^i*b ∧ b ≡ R [MOD k] := by
  have dv : 2^i∣x := Nat.modEq_zero_iff_dvd.mp
    ((eq.of_dvd (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  obtain ⟨b,hb⟩ := dv
  refine ⟨b,thistle_strip legal hb,hb,?_⟩
  rw [hb] at eq
  exact Nat.ModEq.mul_left_cancel' (by positivity : 2^i≠0) eq

theorem thistle_forbid (legal : Ivy x) (eq : x ≡ 2^i*R [MOD 2^i*8])
    (bad : R%4=1 ∨ R%8=3) : False := by
  obtain ⟨b,ok,_,hit⟩ := thistle_read legal eq
  unfold Nat.ModEq at hit
  have := thistle_odd ok (Nat.odd_iff.mpr (by omega))
  omega

#print axioms thistle_strip
#print axioms thistle_odd
#print axioms thistle_read
#print axioms thistle_forbid

end FiveSeedForest
