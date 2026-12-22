import TamariskIdentity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tamarisk_scale (H : Sweetpea e d j h u g m q) (cap : 4*p+g≤u)
    (lo : u<2*w) (hi : w≤u) (ap : 0<A) (size : A≤2^p)
    (md : d ≡ A [MOD 2^w]) :
    1<q ∧ Odd d ∧ Odd A ∧ Odd (2^j-d) ∧ A<d ∧ A%15=1 := by
  have room := H.room
  have gp := H.gap
  have grade := H.grade
  have scale := H.scale
  have split := H.lower.split
  have qp := ginger_low H.lower (m:=m) (by omega) (by omega)
  have oq : 1<q := (Nat.one_le_pow _ _ (by decide : 0<2)).trans_lt qp
  have de := H.eight
  have od : Odd d := Nat.odd_iff.mpr (by omega)
  have ev : 2∣2^j := dvd_pow_self _ (by omega)
  have top := H.lower.below
  have fo : Odd (2^j-d) := Nat.odd_iff.mpr (by omega)
  have sm := Nat.pow_le_pow_right (by decide : 0<2) (show p+1≤w by omega)
  rw [pow_succ] at sm
  have near := H.lower.near
  have dw := Nat.pow_le_pow_right (by decide : 0<2) (show w≤j by omega)
  have am := sycamore_separator H.legal (by omega) ap (by omega) md
  have eq : d%2=A%2 := md.of_dvd (dvd_pow_self 2 (by omega : w≠0))
  exact ⟨oq,od,Nat.odd_iff.mpr (by omega),fo,by omega,am⟩

theorem tamarisk_small (scale : 2*m=u+g) (cap : 4*p+g≤u)
    (qp : 1<q) (upper : q<2^m) (ap : 0<A) (size : A≤2^p) :
    ∃ L, L+2*A=A^2*q ∧ L<2^u := by
  have eq : A^2*q=A*(A*q) := by ring
  have le : 2*A≤A^2*q := by
    have := Nat.le_mul_of_pos_left q ap
    rw [eq,mul_comm 2];exact Nat.mul_le_mul_left A (by omega)
  have high := (Nat.mul_lt_mul_of_pos_left upper (by positivity : 0<A^2)).trans_le
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size 2))
  rw [←pow_mul,←pow_add] at high
  exact ⟨_,Nat.sub_add_cancel le,(Nat.sub_le _ _).trans_lt
    (high.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))⟩

#print axioms tamarisk_scale
#print axioms tamarisk_small

end FiveSeedForest
