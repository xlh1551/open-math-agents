import TithoniaScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {H J L n p q B g D z : ℤ} {k : ℕ}

theorem tth_defect (hp : 0<H) (jp : 0<J)
    (zz : z≤ -2 ∨ 2≤z) (link : z^2*L=J*(1-z*H)) :
    -(J*H)≤L ∧ L≤J*H := by
  have hh : 1≤H := by omega
  have lo : -z^2*H≤1-z*H := by
    have help : 0≤z^2-z := by rcases zz with hz|hz <;> nlinarith only [hz]
    linarith only [mul_nonneg help hp.le]
  have hi : 1-z*H≤z^2*H := by
    have help : 1≤z^2+z := by rcases zz with hz|hz <;> nlinarith only [hz]
    linarith only [mul_le_mul_of_nonneg_right help hp.le,hh]
  have pos := sq_pos_of_ne_zero (show z≠0 by omega)
  constructor <;> apply le_of_mul_le_mul_left _ pos
  · linarith only [link,mul_le_mul_of_nonneg_left lo jp.le]
  linarith only [link,mul_le_mul_of_nonneg_left hi jp.le]

theorem tth_compare (jp : 0<J) (hp : 0<H) (gp : 0≤g) (pp : 0≤p)
    (defect : -(J*H)≤L ∧ L≤J*H) (left : L=J*D-g*n)
    (right : q=B+2*D+8*p*n) (lo : -(8*p*(J*H))≤q-B) (hi : q-B≤8*p*(J*H)) :
    -((g+1)*H)≤D ∧ D≤(g+1)*H := by
  have pos := mul_pos (show 0<g+1 by omega) hp
  have scale := mul_nonneg (by decide : (0:ℤ)≤8) pp
  constructor
  · by_contra! bad
    have neg : n< -(J*H) := by
      by_contra! nt
      linarith only [left,defect.1,mul_le_mul_of_nonneg_left nt gp,mul_lt_mul_of_pos_left bad jp]
    linarith only [right,lo,mul_le_mul_of_nonneg_left neg.le scale,pos,bad]
  by_contra! bad
  have big : J*H<n := by
    by_contra! nt
    linarith only [left,defect.2,mul_le_mul_of_nonneg_left nt gp,mul_lt_mul_of_pos_left bad jp]
  linarith only [right,hi,mul_le_mul_of_nonneg_left big.le scale,pos,bad]

#print axioms tth_defect
#print axioms tth_compare

end FiveSeedForest
