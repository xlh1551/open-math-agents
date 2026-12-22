import FuchsiaThird

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fuchsia_divide (hi : 2^m∣y+2+2^i*f) (ip : 1 ≤ i) (im : i≤m) :
    2^(m-i)∣y/2^i+1+f := by
  have dp := (pow_dvd_pow 2 im).trans hi
  obtain ⟨a,eq⟩ := (Nat.dvd_add_left (dvd_mul_right (2^i) f)).mp dp
  have pos : 0<a := by
    by_contra! no
    rw [show a=0 by omega,mul_zero] at eq
    omega
  have ge : 2≤2^i := Nat.pow_le_pow_right (by decide : 0<2) ip
  have cut : y/2^i+1=a := by
    have splitting : y=2^i-2+2^i*(a-1) := by
      have := Nat.le_mul_of_pos_right (2^i) pos
      rw [Nat.mul_sub,mul_one]
      omega
    rw [splitting,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (show 2^i-2<2^i by omega)]
    omega
  rw [eq,←mul_add] at hi
  rw [cut]
  apply Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^i)
  rw [←pow_add,Nat.add_sub_of_le im]
  exact hi

theorem fuchsia_next (H : Fuchsia D Y w u z) (hi : 2^L*t<z)
    (dt : 2^(w-L)∣Y/2^L+1+t) (ot : t%2=1) (many : t≠1) :
    ∃ i f, i%4=1 ∧ f%2=1 ∧ t=1+2^i*f ∧ 2*(L+i)<w ∧
      2^(L+i)*f<z ∧ 2^(w-(L+i))∣Y/2^(L+i)+1+f := by
  obtain ⟨i,f,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : t-1≠0)
  have co := Nat.odd_iff.mp odd
  have ip : 1 ≤ i := by
    by_contra! small
    rw [show i=0 by omega,pow_zero,one_mul] at eq
    omega
  have tv : t=1+2^i*f := by omega
  have more : 2^(L+i)*f<z := by
    rw [tv,mul_add,mul_one,←mul_assoc,←pow_add] at hi
    have pos : 0<2^L := by positivity
    omega
  have lt := (Nat.le_mul_of_pos_right _ odd.pos).trans_lt more
  have sm := (Nat.pow_lt_pow_left lt (by decide : 2≠0)).trans_le H.small
  rw [←pow_mul,mul_comm (L+i) 2] at sm
  have lw := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp sm
  rw [tv,←add_assoc,add_assoc (Y/2^L)] at dt
  have dv := (pow_dvd_pow 2 (show i+1≤w-L by omega)).trans dt
  have run := delphinium_run H.iy ip (v:=L) (delphinium_minus co dv)
  refine ⟨i,f,by omega,co,tv,lw,more,?_⟩
  rw [pow_add,←Nat.div_div_eq_div_mul,←Nat.sub_sub]
  exact fuchsia_divide dt ip (by omega)

#print axioms fuchsia_divide
#print axioms fuchsia_next

end FiveSeedForest
