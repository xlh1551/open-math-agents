import AbutilonDescent

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem abt_identity (gap : m*p=r+m+t)
    (eq : M*q+D*H+p*b=M*(1+2^u)+C+p*a) :
    (p:ℤ)*abtL m t D C H a b=(r:ℤ)*((C:ℤ)-D*H)+(m+t)*M*((q:ℤ)-1-2^u) := by
  have gg : (m:ℤ)*p=r+m+t := by exact_mod_cast gap
  have ee : (M:ℤ)*q+D*H+p*b=M*(1+(2:ℤ)^u)+C+p*a := by exact_mod_cast eq
  unfold abtL
  push_cast at gg ee ⊢
  linear_combination ((C:ℤ)-D*H)*gg-((m:ℤ)+t)*ee

theorem abt_zero_mod (orr : Odd r) (gap : m*p=r+m+t) (tt : t+1=2*k)
    (dd : D=2^k) (mm : M=2^t)
    (eq : M*q+D*H+p*b=M*(1+2^u)+C+p*a)
    (zero : abtY m D (m*D^2*C:ℕ) (m*D^2*H:ℕ) (abtL m t D C H a b)=0) :
    D*H ≡ C [MOD 2^t] := by
  have de : (2:ℤ)∣(D:ℤ) := by
    have dv : 2∣D := by rw [dd];exact pow_dvd_pow 2 (show 1≤k by omega)
    exact Int.natCast_dvd_natCast.mpr dv
  have common (y : ℕ) : (2:ℤ)^t∣((m*D^2*y:ℕ):ℤ) := by
    have dv : 2^t∣D^2 := by rw [dd,←pow_mul];exact pow_dvd_pow _ (by omega)
    have hit : 2^t∣m*D^2*y := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dv _) _
    exact_mod_cast hit
  have dl : (M:ℤ)∣abtL m t D C H a b := by
    rw [mm,Nat.cast_pow]
    exact abt_zero_lift de t (common C) (common H) zero
  have aux : (M:ℤ)∣(r:ℤ)*((C:ℤ)-D*H) := by
    have lhs := dvd_mul_of_dvd_right dl (p:ℤ)
    rw [abt_identity gap eq] at lhs
    exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_left (M:ℤ) ((m:ℤ)+t)) _)).mp lhs
  have hit : r*(D*H) ≡ r*C [MOD M] := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    rw [←mul_sub]
    exact aux
  rw [mm] at hit
  exact Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_left.mpr orr).pow_left t) hit

theorem abt_force (tt : t+1=2*k) (dd : D=2^k) (hh : H=2^((u+1)/2))
    (alt : C=1 ∨ C=2^u) (hit : D*H ≡ C [MOD 2^t]) : C=2^u ∧ t≤u := by
  have cp : C=2^u := by
    rcases alt with rfl|hi
    · have dv : 2∣D := by rw [dd];exact pow_dvd_pow 2 (show 1≤k by omega)
      have md := hit.of_dvd (show 2∣2^t from pow_dvd_pow _ (show 1≤t by omega))
      have even : 2∣D*H := dvd_mul_of_dvd_left dv _
      unfold Nat.ModEq at md
      omega
    exact hi
  refine ⟨cp,?_⟩
  by_contra! short
  rw [cp,dd,hh,←pow_add] at hit
  have md := hit.of_dvd (pow_dvd_pow 2 (show u+1≤t by omega))
  have dv : 2^(u+1)∣2^(k+(u+1)/2) := pow_dvd_pow _ (by omega)
  have bad := Nat.modEq_zero_iff_dvd.mp (md.symm.trans dv.modEq_zero_nat)
  exact (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (Nat.lt_succ_self u)).not_ge
    (Nat.le_of_dvd (by positivity) bad)

#print axioms abt_identity
#print axioms abt_zero_mod
#print axioms abt_force

end FiveSeedForest
