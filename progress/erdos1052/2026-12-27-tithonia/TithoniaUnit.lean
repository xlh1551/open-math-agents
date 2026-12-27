import TithoniaSigned

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {g : ℕ} {q p H J B n : ℤ}

theorem tth_order (big : 1<g) : ¬(g:ℤ)∣1-2^g := by
  intro dv
  let l := g.minFac
  have prime : l.Prime := Nat.minFac_prime big.ne'
  let : Fact l.Prime := ⟨prime⟩
  have ld : (l:ℤ)∣1-2^g := (show (l:ℤ)∣(g:ℤ) by
    exact_mod_cast (show l∣g from Nat.minFac_dvd g)).trans dv
  have pow : (2:ZMod l)^g=1 := by
    have cast := (CharP.intCast_eq_zero_iff (ZMod l) l _).mpr ld
    push_cast at cast
    exact (sub_eq_zero.mp cast).symm
  have nz : (2:ZMod l)≠0 := by
    intro z
    rw [z,zero_pow (by omega : g≠0)] at pow
    exact zero_ne_one pow
  have dg := orderOf_dvd_of_pow_eq_one pow
  have dl := ZMod.orderOf_dvd_card_sub_one nz
  have one : orderOf (2:ZMod l)=1 := by
    have low := Nat.le_of_dvd (show 0<l-1 from Nat.sub_pos_of_lt prime.one_lt) dl
    have pos := Nat.pos_of_dvd_of_pos dg (by omega)
    by_contra no
    have hi : l≤orderOf (2:ZMod l) := Nat.minFac_le_of_dvd (by omega) dg
    omega
  have bad := orderOf_eq_one_iff.mp one
  exact (one_ne_zero : (1:ZMod l)≠0) (by linear_combination bad)

theorem tth_negative (jp : 0<J) (hp : 2≤H) (ph : H≤p) (qp : 0≤q)
    (base : H^2=2*B) (right : q=1+B+8*p*n)
    (link : (-2)^2*(-(4*J+1)*n)=J*(1- -2*H)) : False := by
  have low : (4*J+1)*(1+B)≥2*p*J*(1+2*H) := by
    have h : (4*J+1)*(1+B)=(4*J+1)*q+2*p*J*(1+2*H) := by
      linear_combination -(4*J+1)*right + 2*p*link
    rw [h]
    exact le_add_of_nonneg_left (mul_nonneg (by omega) qp)
  have ex : 4*(1+B)≤3*H^2 := by nlinarith only [hp,base]
  have mild := mul_le_mul_of_nonneg_left ex (show 0≤4*J+1 by omega)
  have high := mul_le_mul_of_nonneg_right ph (show 0≤2*J*(1+2*H) by
    exact mul_nonneg (by omega) (by omega))
  have step := mul_le_mul_of_nonneg_right (show 3*(4*J+1)≤16*J by omega) (sq_nonneg H)
  linarith only [low,mild,high,step,mul_pos jp (show 0<H by omega)]

#print axioms tth_order
#print axioms tth_negative

end FiveSeedForest
