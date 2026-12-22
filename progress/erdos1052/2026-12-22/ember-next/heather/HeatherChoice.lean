import HeatherSweep

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {r : ℤ}

theorem heather_choice (bad : PoppyBad e d) (H : HeatherRecord e d j h u v m q k r)
    (res : e ≡ c [MOD 2^w]) (wide : 4112≤w) (short : w≤(u+3)/2) :
    3+2*r.natAbs^2≤c*k ∨ c*k=2*r.natAbs^2 := by
  by_cases high : 3+2*r.natAbs^2≤c*k
  · exact Or.inl high
  have md := ((res.symm.mul_right k).add_left q).trans (heather_precision H short)
  have ev := md.of_dvd (pow_dvd_pow 2 (by omega : 3≤w))
  change (q+c*k)%8=(1+2*r.natAbs^2)%8 at ev
  have eight := H.eight
  have small : c*k≤1+2*r.natAbs^2 := by omega
  let Q := 1+2*r.natAbs^2-c*k
  have same : q ≡ Q [MOD 2^w] := by
    apply Nat.ModEq.add_right_cancel' (c*k)
    rw [show Q+c*k=1+2*r.natAbs^2 from Nat.sub_add_cancel small]
    exact md
  have wu : w≤u := by have := H.far;have := H.time;omega
  have inv := (same.symm.mul_right d).trans ((iris_inverse H.lower).of_dvd (pow_dvd_pow 2 wu))
  have cap : r.natAbs≤180 := by have := abs_le.mp H.sm;omega
  have lim := Nat.pow_le_pow_left cap 2
  have bound : Q≤64801 := by unfold Q;omega
  have := heather_inverse bad H.ds H.legal wide bound inv
  right
  unfold Q at this
  omega

theorem heather_early (H : HeatherRecord e d j h u v m q k r)
    (small : Nat.log 2 e<8224) (L : ℕ) :
    5*Nat.log 2 e+18*Nat.log 2 (Nat.log 2 e)≤5*(u+L)+455 := by
  have low : 19≤Nat.log 2 e := Nat.le_log_of_pow_le (by decide) (by have := H.large;omega)
  have lim : Nat.log 2 (Nat.log 2 e)<14 :=
    (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (by omega)
  have := H.dist
  omega

theorem heather_alternative (bad : PoppyBad e d) (H : HeatherRecord e d j h u v m q k r)
    (res : e ≡ c [MOD 2^w]) (wide : Nat.log 2 e≤2*w) (short : w≤(u+3)/2) (low : c≤2^L) :
    5*Nat.log 2 e+18*Nat.log 2 (Nat.log 2 e)≤5*(u+L)+455 ∨
      (8224≤Nat.log 2 e ∧ c*k=2*r.natAbs^2) := by
  by_cases early : Nat.log 2 e<8224
  · exact Or.inl (heather_early H early L)
  rcases heather_choice bad H res (by omega) short with high|eq
  · exact Or.inl (heather_gain H (quinoa_path bad) (by decide : 1%2=1)
      (by rw [one_mul];exact res : 1*e ≡ c [MOD 2^w]) wide short low (by rwa [mul_one]))
  exact Or.inr ⟨by omega,eq⟩

#print axioms heather_choice
#print axioms heather_early
#print axioms heather_alternative

end FiveSeedForest
