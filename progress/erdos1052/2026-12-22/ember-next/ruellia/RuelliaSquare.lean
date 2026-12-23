import QuisqualisBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rll_shift (eq : c+(p+1)=2^(k+1)) (line : n+c=2^k+s)
    (lo : p^2<2^(k+2)*(n+1)) (hi : 2^(k+2)*n<(p+1)^2)
    (last : k=m → 2^(k+2)*(n+1)≤(p+1)^2) :
    (c+1)^2<2^(k+2)*(s+2) ∧ 2^(k+2)*s<c^2 ∧
    (k=m → 2^(k+2)*(s+1)≤c^2) := by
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
  have mul := congrArg (2^(k+2)*·) line
  rw [mul_add,mul_add] at mul
  rw [Nat.mul_succ] at plus lo
  constructor
  · rw [mul_add];omega
  refine ⟨by omega,?_⟩
  intro endpt
  have fin := last endpt
  rw [Nat.mul_succ] at fin ⊢
  omega

theorem rll_sq (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (start : 2≤k) (deep : k≤m) (line : jsnBottom q m k+pavC d k=2^k+s) :
    (pavC d k+1)^2<2^(k+2)*(s+2) ∧ 2^(k+2)*s<(pavC d k)^2 ∧
    (k=m → 2^(k+2)*(s+1)≤(pavC d k)^2) := by
  have big := H.deep
  obtain ⟨lo,hi⟩ := jsn_band H.band start (deep.trans (nym_data bad H).2.1) deep (by omega)
    (rfl : jsnTop d (bayWidth d) (bayHeight d) k=_) (rfl : jsnBottom q m k=_)
  refine rll_shift (pav_sum bad H deep) line lo hi ?_
  rintro rfl
  have oq := H.main.oq
  rw [jsnBottom,Nat.sub_self,pow_zero,Nat.div_one,Nat.sub_add_cancel (by omega : 1≤q)]
  exact qis_endpoint bad H

#print axioms rll_shift
#print axioms rll_sq

end FiveSeedForest
