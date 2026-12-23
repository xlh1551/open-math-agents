import PavoniaPrefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem pav_round (eq : c+(p+1)=2^(k+1)) (small : c^2≤2^(k+2))
    (lo : p^2<2^(k+2)*(n+1)) (hi : 2^(k+2)*n<(p+1)^2) :
    n+c+1=2^k ∨ n+c+1=2^k+1 := by
  have plus : p^2+2^(k+2)*(c+1)=2^(k+2)*2^k+(c+1)^2 := by
    rw [show 2^(k+2)=(2:ℕ)^k*4 by rw [pow_add];norm_num]
    rw [pow_succ] at eq
    have z : 2^k*2=p+(c+1) := by omega
    nlinarith only [congrArg (· ^ 2) z,congrArg (· * (c+1)) z]
  have minus : (p+1)^2+2^(k+2)*c=2^(k+2)*2^k+c^2 := by
    rw [show 2^(k+2)=(2:ℕ)^k*4 by rw [pow_add];norm_num]
    rw [pow_succ] at eq
    have z : 2^k*2=(p+1)+c := by omega
    nlinarith only [congrArg (· ^ 2) z,congrArg (· * c) z]
  have dn : 2^k<n+c+2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^(k+2))
    rw [show n+c+2=n+1+(c+1) by omega,mul_add]
    omega
  have up : n+c<2^k+1 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^(k+2))
    rw [mul_add,Nat.mul_succ]
    omega
  omega

theorem pav_pair (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (zero : pavC d a=0)
    (start : 2≤k) (ak : a≤k) (narrow : k≤2*a+2) (deep : k≤m) :
    jsnBottom q m k+pavC d k+1=2^k ∨ jsnBottom q m k+pavC d k+1=2^k+1 := by
  have cap := pav_above bad H deep zero ak
  have sq : (pavC d k)^2≤2^(k+2) := by
    apply (Nat.pow_le_pow_left cap.le 2).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have big := H.deep
  obtain ⟨lo,hi⟩ := jsn_band H.band start (deep.trans (nym_data bad H).2.1) deep (by omega)
    (rfl : jsnTop d (bayWidth d) (bayHeight d) k=_) (rfl : jsnBottom q m k=_)
  exact pav_round (pav_sum bad H deep) sq lo hi

def pavY (d m k : ℕ) := (d-1)/2^(m-k)

theorem pav_copy (H : EndiveRecord e d j h u g m t f x q) (tk : t≤k+1)
    (deep : k+1≤m) :
    ∃ b∈[0,1], jsnBottom q m (k+1)=2*jsnBottom q m k+b ∧
      pavY d m (k+1)=2*pavY d m k+b := by
  have off := H.offset
  have ux := H.ux
  obtain ⟨b,hb,eq⟩ := jsn_child (y:=q-1) deep
  refine ⟨b,hb,eq,?_⟩
  have l := nerine_shift H.main (show j-x=m-k+(k+1-t) by omega)
  have r := nerine_shift H.main (show j-x=m-(k+1)+(k+1-t+1) by omega)
  rw [pow_succ' 2 (k+1-t),mul_assoc,mul_assoc,eq] at r
  unfold pavY
  omega

theorem pav_bound (H : EndiveRecord e d j h u g m t f x q) (deep : k≤m) :
    jsnBottom q m k<2^k := by
  have big := H.deep
  have le := (lantana_bound H.band).2
  rw [show m-2+2=m by omega] at le
  unfold jsnBottom
  rw [Nat.div_lt_iff_lt_mul (by positivity),←pow_add,Nat.add_sub_of_le deep]
  have := H.main.oq
  omega

#print axioms pav_round
#print axioms pav_pair
#print axioms pav_copy
#print axioms pav_bound

end FiveSeedForest
