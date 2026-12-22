import HibiscusScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_band {δ T : ℕ} (pos : 0<δ) (cap : δ<2^T) (rp : 0<r)
    (near : 2*r≤a) (dv : 2^a+δ∣2^(3*a+r)+1) :
    a≤4*T ∧ 4*a≤2*r+13*T+1 ∧
      (min r (a-2*r)+4*a<2*r+13*T+1 ∨ min r (a-2*r)+a<4*T+3) := by
  have shape : (2:ℕ)^a=(2^r)^2*2^(a-2*r) := by rw [←pow_mul,←pow_add];congr 1;omega
  have two : 1<(2:ℕ)^r := Nat.one_lt_two_pow rp.ne'
  rw [add_comm (3*a),pow_add,mul_comm 3,pow_mul] at dv
  obtain ⟨K,L,kp,lp,ek,el,one,three⟩ := hibiscus_cubic shape pos two dv
  obtain ⟨W,wp,hw,cube⟩ := hibiscus_cube (by omega) one three
  have ne := hibiscus_distinct two (by positivity) kp hw cube
  have hit := hibiscus_mod lp wp cube ne
    (pow_dvd_pow 2 (min_le_left r (a-2*r))) (pow_dvd_pow 2 (min_le_right r (a-2*r)))
  have kc : K*2^a<2^(r+3*T) := by
    rw [pow_add,mul_comm 3 T,pow_mul]
    have cmp := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left cap (by decide : (3:ℕ)≠0))
      (show 0<2^r by positivity)
    have := Nat.mul_le_mul_right K (Nat.le_add_right (2^a) δ)
    rw [mul_comm K]
    omega
  have lc : L*2^a<2^(4*T)+2^(a-r) := by
    rw [mul_comm 4 T,pow_mul]
    rw [←pow_add,show r+(a-2*r)=a-r by omega] at el
    have := Nat.pow_lt_pow_left cap (by decide : (4:ℕ)≠0)
    have := Nat.mul_le_mul_right L (Nat.le_add_right (2^a) δ)
    rw [mul_comm L]
    omega
  have bound : a≤4*T := by
    by_contra! low
    have hi := Nat.pow_le_pow_right (by decide : 0<2) (show 4*T≤a-1 by omega)
    have lo := Nat.pow_le_pow_right (by decide : 0<2) (show a-r≤a-1 by omega)
    have := Nat.le_mul_of_pos_left (2^a) lp
    have : 2^(a-1)*2=(2:ℕ)^a := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    omega
  have ll : L*2^a<2^(4*T+1) := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show a-r≤4*T by omega)
    rw [pow_succ]
    omega
  exact ⟨bound,hibiscus_scale kp lp wp kc ll hw hit⟩

#print axioms hibiscus_band

end FiveSeedForest
