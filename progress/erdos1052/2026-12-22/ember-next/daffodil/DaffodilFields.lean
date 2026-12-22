import DaffodilRaw

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem daffodil_side (side : KalmiaSide e d j h u q C) (high : 3≤h)
    (pos : 0<u) (sm : q<2^m) (scale : 2*m=u+(e+4-4*h))
    (low : 4*h≤e+1) (res : d%8=1) (near : (2^j-d)*2^h≤2*2^j) :
    ∃ l, DaffodilData j l (j-h+1) m (2^j-d) (2^(j-h+1)-(2^j-d)) q q C := by
  obtain ⟨l,_,cc,eq,oq,hj,lo,_,main⟩ := crocus_side side pos
  have below : d<2^j := by have : 0<2^(j-h) := (by positivity);omega
  have strict := fern_strict high hj below res near
  have ev := dvd_pow_self 2 (by omega : j≠0)
  have el := dvd_pow_self 2 (by omega : j-h+1≠0)
  have kd : 0<C := by
    by_contra! no
    rw [show C=0 by omega,mul_zero] at eq
    have : 0<2^u := (by positivity)
    omega
  refine ⟨l,?_,by omega,by omega,by omega,?_,oq,sm.le,kd,?_,?_⟩
  · rw [mul_comm q (2^j)]
    exact main
  · exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega : j-h+1-m-1≤j-h)).trans lo
  · exact cc.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · rcases side with ⟨rfl,H⟩|⟨rfl,x,a,rfl,H⟩
    · rw [mul_one] at eq
      have := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp eq.le
      have := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp eq.ge
      have := H.split
      omega
    rw [←pow_add] at eq
    have := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp eq.le
    have := H.split
    have := H.lt
    omega

theorem daffodil_multiply {W : ℕ} (H : DaffodilData j u l f D R q B k)
    (odd : W%2=1) (cap : W≤2^p) :
    DaffodilData j u (l+p) (f+2*p) (W*D) (2^(l+p)-W*D) (W*q) (W^2*B) (W^2*k) := by
  have wp : 0<W := by omega
  have dp := H.pos
  have comp := H.comp
  have oddR := H.odd
  have lt : W*D<2^(l+p) := by
    rw [add_comm,pow_add]
    exact Nat.mul_lt_mul_of_le_of_lt cap (by omega) (by positivity)
  have ev : 2∣2^l := dvd_pow_self 2 (by
    intro z;rw [z,pow_zero] at comp;omega)
  have ev' : 2∣2^(l+p) := ev.trans (pow_dvd_pow _ (by omega))
  have od : D%2=1 := by omega
  have wd : W*D%2=1 := by rw [Nat.mul_mod,odd,od]
  have kp := H.kp
  refine ⟨?_,by omega,by omega,by positivity,?_,?_,?_,by positivity,?_,?_⟩
  · linear_combination W^2 * H.eq
  · exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega : l+p-(f+2*p)-1≤l-f-1)).trans
      (H.floor.trans (Nat.le_mul_of_pos_left _ wp))
  · rw [Nat.mul_mod,odd,H.oq]
  · apply (Nat.mul_le_mul cap H.small).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply (Nat.mul_le_mul (Nat.pow_le_pow_left cap 2) H.cap).trans
    rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have := H.width;omega

#print axioms daffodil_side
#print axioms daffodil_multiply

end FiveSeedForest
