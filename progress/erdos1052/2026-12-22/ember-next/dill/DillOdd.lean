import DillWord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem dill_odd (main : A*d^2+C ≡ d*q [MOD 2^j])
    (big : 1<d) (below : d<2^j) (le : C≤A*d)
    (parity : A*d%2≠C%2) : q≠A+C := by
  intro same
  let t := A*d-C
  have tc : t+C=A*d := Nat.sub_add_cancel le
  have odd : Odd t := Nat.odd_iff.mpr (by omega)
  have step : t*d ≡ t*1 [MOD 2^j] := by
    apply Nat.ModEq.add_right_cancel' (C*d+C)
    rw [show t*d+(C*d+C)=(t+C)*d+C by ring,tc,
      show A*d*d+C=A*d^2+C by ring,
      show t*1+(C*d+C)=t+C+C*d by ring,tc,
      show A*d+C*d=d*q by rw [same];ring]
    exact main
  have hit := Nat.ModEq.cancel_left_of_coprime
    ((Nat.coprime_two_right.mpr odd).pow_right j).symm step
  exact big.ne (hit.eq_of_lt_of_lt below (by omega)).symm

theorem dill_ne (main : A*d^2+C ≡ d*q [MOD 2^j]) (big : 1<d)
    (below : d<2^j) (near : 2^j<2*d) (eight : d%8=1)
    (pos : 1≤u) (size : u<j) (kind : A=1 ∧ C=2^u ∨ A=2^u ∧ C=1) :
    q≠A+C := by
  have even : 2^u%2=0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : u≠0))
  apply dill_odd main big below
  · rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have bound := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show u+1≤j by omega)
      rw [pow_succ] at bound
      omega
    exact Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · omega
  rw [Nat.mul_mod,even]
  simp

#print axioms dill_odd
#print axioms dill_ne

end FiveSeedForest
