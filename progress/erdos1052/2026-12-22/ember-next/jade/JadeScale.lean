import JadeSmall

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jade_scale (large : 65536≤e) (cap : 2*q≤2^u) (old : e≤4*2^u+q+4) :
    13≤u ∧ 32*2^((u+3)/2)≤2^u ∧ 8∣2^u ∧ 8∣2^((u+3)/2) ∧ 3<2^((u+3)/2) := by
  have low : 13≤u := by
    by_contra! small
    have := Nat.pow_le_pow_right (by decide : 0<2) (show u≤12 by omega)
    omega
  have mid : 3≤(u+3)/2 := by omega
  refine ⟨low,?_,pow_dvd_pow 2 (by omega : 3≤u),pow_dvd_pow 2 mid,?_⟩
  · rw [show (32:ℕ)=2^5 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : (3:ℕ)<2^3) (Nat.pow_le_pow_right (by decide) mid)

theorem jade_lift (H : PeonyLower e d j h u q)
    (gap : 9≤e+4-4*h) : 2*2^((u+3)/2)<q := by
  have split := H.split
  have hj := H.ha
  have hi := H.below
  have pos : 0<2^((u+3)/2) := by positivity
  have scale : 2^j*(2*2^((u+3)/2))≤2^u*(2^(j-h))^2 := by
    rw [←pow_succ',←pow_add,←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have cap := scale.trans (Nat.mul_le_mul_left (2^u) (Nat.pow_le_pow_left H.low 2))
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le d)
  exact (Nat.mul_lt_mul_of_pos_right hi (by positivity : 0<2*2^((u+3)/2))).trans_le
    (cap.trans (by rw [←H.first];omega))

theorem jade_small_mod (dv : 120*e∣d-1) (dp : 0<d) :
    d ≡ 1 [MOD e] ∧ d ≡ 1 [MOD 15] ∧ d%8=1 := by
  have md : d ≡ 1 [MOD 120*e] := ((Nat.modEq_iff_dvd' dp).mpr dv).symm
  have divides : 120∣d-1 := dvd_trans (dvd_mul_right _ _) dv
  exact ⟨md.of_dvd (dvd_mul_left _ _),by change d%15=1%15;omega,by omega⟩

#print axioms jade_scale
#print axioms jade_lift
#print axioms jade_small_mod

end FiveSeedForest
