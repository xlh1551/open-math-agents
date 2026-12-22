import GladiolusNegative

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem glad_half (H : Sweetpea e d j h u g m q) (oh : h%2=1)
    (edge : m=u+1) (qp : 1<q) (lt : q<2^u+1) (eq : d=1+2^n*X) :
    n+2≤u := by
  by_contra! no
  have up := H.odd.pos
  obtain ⟨phase,_,_,md⟩ := glad_phase H oh
  have jm : j%4=1 := by omega
  rw [jm,show (2^(1:ℕ)-1)^2=1 by decide,mul_one] at md
  have low : d ≡ 1 [MOD 2^(u-1)] := by
    rw [eq]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _)
  have hit := (dog_match (iris_inverse H.lower) (show u-1≤u by omega)).mpr low
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_dvd' qp.le).mp hit.symm
  have pw : 2^u=2^(u-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel up]
  have one : w=1 := by
    by_contra! neq
    have wp : 0<w := by by_contra! bad;rw [show w=0 by omega,mul_zero] at hw;omega
    have := Nat.mul_le_mul_left (2^(u-1)) (show 2≤w by omega)
    omega
  rw [one,mul_one] at hw
  have aux := bell_even (show (u-1)%2=0 by have := Nat.odd_iff.mp H.odd;omega)
  unfold Nat.ModEq at md
  omega

theorem glad_low (H : Sweetpea e d j h u g m q) (oh : h%2=1) (more : u<m)
    (lt : q<2^u+1) (hit : 2^w∣d-1) : w+min w u<m := by
  have bot := bell_quotient H
  have edge : m=u+1 := by
    by_contra! no
    have lim := Nat.pow_le_pow_right (by decide : 0<2) (show u+2≤m by omega)
    rw [pow_add] at lim
    omega
  have sc := H.scale
  have gr := H.grade
  have gp := H.gap
  have gt := ginger_low H.lower (m:=m) (by omega) (by omega)
  have qp := (Nat.one_le_pow _ _ (by decide : 0<2)).trans_lt gt
  have md : d ≡ 1 [MOD 2^w] := ((Nat.modEq_iff_dvd' H.lower.big.le).mpr hit).symm
  obtain ⟨n,X,le,ox,eq⟩ := tamarisk_factor H.lower.big md
  have dep := glad_half H oh edge qp lt eq
  by_contra! ge
  exact glad_isolate H (P:=2^u+1-q) (by omega) qp eq ox dep (by omega)

#print axioms glad_half
#print axioms glad_low

end FiveSeedForest
