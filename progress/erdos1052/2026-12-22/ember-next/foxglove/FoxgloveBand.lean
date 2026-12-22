import FoxgloveExact

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem fox_band (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) (2*bayWidth d-e) t m q) :
    LantanaBand d (bayWidth d) (bayWidth d-bayHeight d)
      (2^bayWidth d-d) (m-2) q ∧ 2*m=(2*bayWidth d-e)+(e+4-4*bayHeight d) := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨l,t',f',x',q',A⟩ := endive_data D free fail upper
  have dist : elmDistance (padicValNat 2 n) (2*bayWidth d)=2*bayWidth d-padicValNat 2 n := by
    unfold elmDistance;omega
  rw [dist] at A
  have sc := A.scale
  have gr := A.grade
  have sz := H.scale
  have lm : l=m := by omega
  have eq : q'=q := by
    have a := A.main.first
    have b := H.high.first
    rw [←A.ux] at a
    rw [←H.hu] at b
    exact Nat.eq_of_mul_eq_mul_left (by have := H.high.big;omega : 0<d) (a.symm.trans b)
  subst l q'
  exact ⟨A.band,sc⟩

theorem fox_lower (H : EustData e d f x j h u t m q)
    (wide : 8*u+64≤j) (big : 180 < |R|) (eq : (q:ℤ)=2^u+(1-2^t*R)^2) :
    3*(2^u)^2+4≤4*q := by
  obtain ⟨T,sq,adj⟩ := eust_square eq
  rw [←Int.natCast_natAbs] at big
  have lo := fox_exact H wide (by omega) eq
  have one := Nat.le_mul_of_pos_left R.natAbs (show 0<2^t by positivity)
  by_cases small : 2^u≤3
  · have cmp := Nat.pow_le_pow_left (by omega : 4≤T) 2
    have top := Nat.pow_le_pow_left small 2
    linarith only [sq,cmp,top,Nat.zero_le (2^u)]
  have pos : 1≤2^u := by omega
  have cmp := Nat.pow_le_pow_left (show 2^u-1≤T by omega) 2
  have aux := Nat.sub_add_cancel pos
  nlinarith only [sq,cmp,aux,congrArg (· ^ 2) aux,Nat.mul_le_mul_left (2^u) (show 4≤2^u by omega)]

theorem fox_middle (H : EustData e d f x j h u t m q)
    (band : LantanaBand d j (j-h) (2^j-d) (m-2) q)
    (ev : m%2=1) (lo : 3*(2^u)^2+4≤4*q) : 2*u+1≤m ∧ 9*(2^u)^2<8*q := by
  have up := H.top
  have dn := H.bot
  rw [←pow_mul,mul_comm u 2] at lo ⊢
  have low : 2*u≤m := by
    by_contra! no
    have lt := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤2*u by omega)
    rw [pow_succ] at lt
    omega
  refine ⟨by omega,?_⟩
  by_contra! hi
  have high : m≤2*u+2 := by
    by_contra! no
    have lt := Nat.pow_le_pow_right (by decide : 0<2) (show 2*u+3≤m by omega)
    rw [pow_add] at lt
    omega
  have ou := H.time
  have eq : 2^(2*u)=2^(m-2)*2 := by rw [←pow_succ,show m-2+1=2*u by omega]
  exact lantana_middle band (by omega) (by omega)

#print axioms fox_band
#print axioms fox_lower
#print axioms fox_middle

end FiveSeedForest
