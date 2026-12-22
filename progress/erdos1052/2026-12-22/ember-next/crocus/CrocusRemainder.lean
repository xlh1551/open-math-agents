import CrocusPeriod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem crocus_remainder (per : CrocusPeriodic x a v p) (hp : 0<p) :
    ∃ W T : ℤ, 1≤W ∧ W%2=1 ∧ |W|≤2^p ∧ |T|≤2^(a+p) ∧
      |-W-T|≤2^(a+p) ∧ (2:ℤ)^(a+v) ∣ W*x-T := by
  let W := (2:ℤ)^p-1
  let r := ((x%2^a:ℕ):ℤ)
  let z := ((x/2^a%2^p:ℕ):ℤ)
  have wp : 1≤W := by
    have := crocus_pow (show 1≤p by omega)
    unfold W;norm_num at this;omega
  have wo : W%2=1 := by have := dvd_pow_self (2:ℤ) hp.ne';unfold W;omega
  have wu : W≤2^p := by unfold W;omega
  have r0 : 0≤r := by unfold r;positivity
  have z0 : 0≤z := by unfold z;positivity
  have ru : r<2^a := by unfold r;exact_mod_cast Nat.mod_lt x (by positivity : 0<2^a)
  have zu : z<2^p := by unfold z;exact_mod_cast Nat.mod_lt (x/2^a) (by positivity : 0<2^p)
  have low := mul_nonneg (show 0≤W by omega) r0
  have high := mul_le_mul wu (show r+1≤2^a by omega) (by omega) (by positivity)
  rw [mul_add,mul_one,mul_comm (2^p:ℤ) (2^a),←pow_add] at high
  have mid := mul_le_mul_of_nonneg_left zu.le (by positivity : (0:ℤ)≤2^a)
  rw [←pow_add] at mid
  have mp := mul_nonneg (by positivity : (0:ℤ)≤2^a) z0
  exact ⟨W,W*r-2^a*z,wp,wo,abs_le.mpr (by omega),abs_le.mpr (by omega),
    abs_le.mpr (by omega),crocus_div per⟩

theorem crocus_complement {W T : ℤ} (dx : D+x+1=2^j) (stop : a+v≤j)
    (dvd : (2:ℤ)^(a+v) ∣ W*x-T) : (2:ℤ)^(a+v) ∣ W*D-(-W-T) := by
  have eq : (D:ℤ)+x+1=2^j := by exact_mod_cast dx
  have id : W*D-(-W-T) = W*2^j-(W*x-T) := by
    linear_combination W*eq
  rw [id]
  exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow _ stop) _) dvd

#print axioms crocus_remainder
#print axioms crocus_complement

end FiveSeedForest
