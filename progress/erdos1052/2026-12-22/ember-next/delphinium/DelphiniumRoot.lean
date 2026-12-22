import DelphiniumReduction

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem delphinium_root (H : Delphinium D Y w u z) (val : z=1+2^v+2^L*s)
    (vl : v<L) (lw : 2*L<w)
    (ru : r≤u) (rv : r≤L+v) :
    (1+2^v)*(D+1+2^L*s) ≡ 1 [MOD 2^r] := by
  have room := H.room
  have high : z ≡ 1 [MOD 2^v] := by
    rw [val]
    have dv := dvd_mul_of_dvd_left (pow_dvd_pow 2 vl.le) s
    have eq := (dvd_refl (2^v)).modEq_zero_nat
    simpa only [add_zero] using (eq.add_left 1).add dv.modEq_zero_nat
  have dm : D+1 ≡ 1 [MOD 2^v] := by
    have eq := high.mul_left (D+1)
    rw [mul_one] at eq
    exact eq.symm.trans (H.root v (by omega) (by omega))
  have md : (1+2^v)*(2^L*s) ≡ (D+1)*(2^L*s) [MOD 2^r] := by
    have left : 1+2^v ≡ 1 [MOD 2^v] := by
      simpa only [add_zero] using (dvd_refl (2^v)).modEq_zero_nat.add_left 1
    have aux := ((left.trans dm.symm).mul_right s).mul_right' (2^L)
    rw [←pow_add] at aux
    rw [mul_comm (2^L) s,←mul_assoc,←mul_assoc]
    exact aux.of_dvd (pow_dvd_pow 2 (by omega))
  rw [mul_add, mul_comm (1+2^v) (D+1)]
  refine (md.add_left _).trans ?_
  rw [←mul_add,←val]
  exact H.root r ru (by omega)

#print axioms delphinium_root

end FiveSeedForest
