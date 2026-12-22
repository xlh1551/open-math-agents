import MimosaBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem mim_positive (H : Sweetpea e d j h u g m q)
    (ap : 0<A) (size : A≤2^p) (md : d ≡ A [MOD 2^w]) (le : w≤u) :
    min (3*w) (u+w)≤3*p+u+g+1 := by
  by_contra! short
  have gap := H.gap
  have sc := H.scale
  have width := H.room
  let l := min (3*w) (u+w)
  have sm := Nat.pow_le_pow_right (by decide : 0<2) (show p+1≤w by omega)
  rw [pow_succ] at sm
  have am := sycamore_separator H.legal H.lower.big.le ap (by omega) md
  obtain ⟨z,val,dv⟩ := mim_zero H md le ap
  obtain ⟨C,cp,shape,cap⟩ := mim_factor (2^u) A z
  have oq : Odd q := by
    have eq := H.lower.first
    have even := dvd_mul_of_dvd_left (dvd_pow_self 2 H.odd.pos.ne') ((2^j-d)^2)
    have odd : Odd (d*q) := Nat.odd_iff.mpr (by omega)
    exact (Nat.odd_mul.mp odd).2
  have main := H.lower.main.of_dvd (pow_dvd_pow 2 (show l≤j by unfold l;omega))
  have room : 2^l∣(2^w)^3 := by
    rw [←pow_mul,mul_comm w 3]
    exact pow_dvd_pow _ (min_le_left _ _)
  have deep : 2^l∣2^u*2^w := by rw [←pow_add];exact pow_dvd_pow _ (min_le_right _ _)
  have lift := mim_lift main ((Nat.coprime_two_left.mpr oq).pow_left l) md val dv shape room deep
  have small := mim_size size H.upper (by omega : u<2*m) val cap (show 3*p+2*m+2≤l by unfold l;omega)
  have low := sycamore_separator H.legal H.lower.big.le (Nat.mul_pos ap cp) (by omega) lift
  exact mim_three am H.odd shape low

theorem mim_half (H : Sweetpea e d j h u g m q)
    (ap : 0<A) (size : A≤2^p) (md : d ≡ A [MOD 2^w]) :
    u≤6*p+2*g+1 ∨ 4*w<u+g+4*p := by
  by_contra! fail
  have ou := Nat.odd_iff.mp H.odd
  have ext := dog_extend H ap size (by omega) md (by omega)
  have := mim_positive H ap size ext (by omega)
  omega

#print axioms mim_positive
#print axioms mim_half

end FiveSeedForest
