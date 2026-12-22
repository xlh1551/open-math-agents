import YlangTransfer

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def YlangStep (D a : ℕ) : Prop := ∃ o : ℕ, Odd o ∧ D = 2^a*o

theorem ylang_step (pos : 0 < D) : YlangStep D (padicValNat 2 D) := by
  have hit : 2^(padicValNat 2 D) ∣ D := (padicValNat_dvd_iff_le pos.ne').mpr le_rfl
  obtain ⟨o,eq⟩ := hit
  refine ⟨o,Nat.odd_iff.mpr ?_,eq⟩
  by_contra no
  have even : 2 ∣ o := by omega
  have dv : 2^(padicValNat 2 D+1) ∣ D := by
    rw [pow_succ]
    exact dvd_trans (Nat.mul_dvd_mul_left _ even) (dvd_of_eq eq.symm)
  have := (padicValNat_dvd_iff_le pos.ne').mp dv
  omega

theorem ylang_step_low (step : YlangStep D a) (E i l : ℕ) :
    E+D*i ≡ E+D*l [MOD 2^a] := by
  obtain ⟨o,_,rfl⟩ := step
  rw [mul_assoc,mul_assoc _ o l]
  exact Nat.ModEq.add_left E ((dvd_mul_right (2^a) (o*i)).modEq_zero_nat.trans
    (dvd_mul_right (2^a) (o*l)).zero_modEq_nat)

theorem ylang_cancel (step : YlangStep D a) (k4 : k%4=2)
    (hit : (E+D*i)*k ≡ (E+D*l)*k [MOD 2^(a+1+j)]) : i ≡ l [MOD 2^j] := by
  obtain ⟨o,odd,rfl⟩ := step
  have ok : Odd (k/2) := Nat.odd_iff.mpr (by omega)
  have aux (x : ℕ) : 2^a*o*x*k=2^(a+1)*(o*(k/2)*x) := by
    rw [pow_succ]
    calc
      _ = 2^a*o*x*(2*(k/2)) := congrArg (2^a*o*x*·) (by omega)
      _ = _ := by ring
  rw [add_mul,add_mul,aux,aux,pow_add (2:ℕ) (a+1)] at hit
  have mid := Nat.ModEq.mul_left_cancel' (by positivity : 2^(a+1) ≠ 0)
    (Nat.ModEq.add_left_cancel' _ hit)
  exact Nat.ModEq.cancel_left_of_coprime
    ((Nat.coprime_two_right.mpr (odd.mul ok)).pow_right j).symm mid

#print axioms ylang_step
#print axioms ylang_step_low
#print axioms ylang_cancel

end FiveSeedForest
