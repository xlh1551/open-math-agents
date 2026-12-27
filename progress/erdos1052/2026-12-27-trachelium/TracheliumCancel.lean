import TithoniaAll

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {R l c x p q p' q' : ℕ} {X Y Z : ℤ}

theorem tcl_cancel (cp : 0<c) (cap : c≤2^l) (dv : 2^(R+l)∣c*x) : 2^R∣x := by
  induction l generalizing c with
  | zero =>
    rw [pow_zero] at cap
    simpa only [show c=1 by omega,one_mul,Nat.add_zero] using dv
  | succ l ih =>
    by_cases even : 2∣c
    · obtain ⟨a,rfl⟩ := even
      rw [pow_succ] at cap
      rw [←Nat.add_assoc,pow_succ',mul_assoc] at dv
      exact ih (c:=a) (by omega) (by omega) (Nat.dvd_of_mul_dvd_mul_left (by decide) dv)
    have odd : Odd c := Nat.odd_iff.mpr (by omega)
    have cop := (Nat.coprime_two_right.mpr odd).symm.pow_left (R+(l+1))
    exact (pow_dvd_pow 2 (by omega : R≤R+(l+1))).trans (cop.dvd_of_dvd_mul_left dv)

theorem tcl_affine (cp : 0<c) (cap : c≤2^l) (odd : Odd Z.natAbs)
    (left : X*((q:ℤ)-Y)=Z*((c:ℤ)*p)) (right : X*((q':ℤ)-Y)=Z*((c:ℤ)*p'))
    (same : q ≡ q' [MOD 2^(R+l)]) : p ≡ p' [MOD 2^R] := by
  have link : Z*((c:ℤ)*((p':ℤ)-p))=X*((q':ℤ)-q) := by
    linear_combination left-right
  have dv : ((2^(R+l):ℕ):ℤ)∣Z*((c:ℤ)*((p':ℤ)-p)) := by
    rw [link]
    exact dvd_mul_of_dvd_right (Nat.modEq_iff_dvd.mp same) _
  have nd := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast] at nd
  have cop := (Nat.coprime_two_right.mpr odd).symm.pow_left (R+l)
  apply Nat.modEq_iff_dvd.mpr
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  exact tcl_cancel cp cap (cop.dvd_of_dvd_mul_left nd)

#print axioms tcl_cancel
#print axioms tcl_affine

end FiveSeedForest
