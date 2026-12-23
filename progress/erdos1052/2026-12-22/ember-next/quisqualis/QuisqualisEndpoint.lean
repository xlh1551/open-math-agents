import QuisqualisResidue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P : ℕ}

theorem qis_round (H : Urena D X w q P M E) (wm : m=w+2)
    (cap : 2^m*D≤(p+1)*X) : 2^(m+2)*q≤(p+1)^2 := by
  have err := (Nat.mul_le_mul_right E (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : m+2≤w+6))).trans_lt H.tiny
  have ax := congrArg (fun z : ℕ => (p+1)^2*z) H.ax
  have lim := Nat.mul_le_mul_left M (Nat.pow_le_pow_left cap 2)
  rw [mul_pow,mul_pow,←pow_mul,show m*2=m+2+w by omega,pow_add 2 (m+2) w] at lim
  have bound : 2^(m+2)*(M*D^2)≤P*(p+1)^2 := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<(2:ℕ)^w)
    nlinarith only [ax,lim]
  have id := congrArg (fun z : ℕ => 2^(m+2)*z) H.id
  by_contra! no
  have large := Nat.mul_le_mul_left P (show (p+1)^2+1≤2^(m+2)*q by omega)
  nlinarith only [id,large,err,bound]

theorem qis_endpoint (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) :
    2^(m+2)*q≤(jsnTop d (bayWidth d) (bayHeight d) m+1)^2 := by
  have sc := H.scale
  have grade := H.grade
  have mp := H.deep
  have qp := H.main.oq
  have top := (lantana_bound H.band).2
  rw [show m-2+2=m by omega] at top
  have even : 2∣(2:ℕ)^m := dvd_pow_self 2 (by omega)
  obtain ⟨M,E,U⟩ := urena_data (C:=2^u) (u:=u) (m:=m) (w:=m-2) bad
    (Or.inr ⟨rfl,f,x,H.ux,H.main⟩) (by omega) (by omega) (by omega)
  apply qis_round U (by omega)
  have le := (nym_data bad H).2.1
  have hit := (nerine_floor (2^bayWidth d-d)
    (by positivity : 0<(2:ℕ)^(bayWidth d-bayHeight d-m))).2
  have mul := Nat.mul_le_mul_left (2^m) hit.le
  rw [mul_left_comm (2^m) (_+1),←pow_add,Nat.add_sub_of_le le] at mul
  exact mul

theorem qis_obstruction (eq : c+(p+1)=2^(m+1)) (small : c^2<2^(m+2))
    (up : 2^(m+2)*q≤(p+1)^2) : q+c≤2^m := by
  have sq : (p+1)^2+2^(m+2)*c=2^(m+2)*2^m+c^2 := by
    rw [show 2^(m+2)=(2:ℕ)^m*4 by rw [pow_add];norm_num]
    rw [pow_succ] at eq
    have z : 2^m*2=(p+1)+c := by omega
    nlinarith only [congrArg (· ^ 2) z,congrArg (· * c) z]
  suffices q+c<2^m+1 by omega
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(m+2))
  rw [mul_add,Nat.mul_succ]
  omega

theorem qis_room (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (floor : t/2≤a) (cap : a≤t-1) (zero : pavC d a=0) : 2*a+2<m := by
  have off := H.offset
  have ou := H.ou
  by_contra! shallow
  have line := (qis_double (r:=m-t) bad H tp floor cap zero (by omega) (by omega)).1
  rw [Nat.add_sub_of_le (show t≤m by omega),jsnBottom,Nat.sub_self,pow_zero,Nat.div_one] at line
  have small : (pavC d m)^2<2^(m+2) := by
    have lt := pav_above bad H le_rfl zero (by omega)
    apply (Nat.pow_lt_pow_left lt (by decide : 2≠0)).trans_le
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have oq := H.main.oq
  have fin := qis_obstruction (pav_sum bad H le_rfl) small (qis_endpoint bad H)
  omega

#print axioms qis_round
#print axioms qis_endpoint
#print axioms qis_obstruction
#print axioms qis_room

end FiveSeedForest
