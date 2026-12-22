import NasturtiumSolution

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure NastData (u d q A w n a t : ℕ) : Prop where
  le : w≤n
  split : 2*n+t=u
  odd : Odd t
  oa : Odd a
  eq : A*q+1=a*2^n
  eight : A%8=7
  digits : NastPrefix n (d-1) A a (2^t*A^2)

theorem nast_data (H : Sweetpea e d j h u g m q) (dv : 2^w∣d+A)
    (size : A≤2^p) (early : 2*w<u) (deep : 3*p+2*m<3*w) :
    ∃ n a t, NastData u d q A w n a t ∧
      (4*p+3*m<4*w → t+3≤n ∧ 7≤n ∧ A*(a^3+3*a*(2^t*A^2))<2^n) := by
  obtain ⟨n,a,le,odd,eq,below⟩ := nast_order H dv size early deep
  let t := u-2*n
  have split : 2*n+t=u := by unfold t;omega
  have gap := H.gap
  have sc := H.scale
  have ou := Nat.odd_iff.mp H.odd
  have a8 : A%8=7 := by
    have hit : 8∣d+A := (pow_dvd_pow 2 (by omega : 3≤w)).trans dv
    have := H.eight
    omega
  obtain ⟨small,low⟩ := nast_scale size H.upper (by omega) eq le (t:=t) (by omega) gap
  obtain ⟨two,three⟩ := nast_coeff (by positivity) small low
  have room := nast_fit size two (by omega : p+1+(p+m-w)*2≤n)
  have sol := nast_solution H eq split
  have block := nast_prefix (by omega) H.legal (Nat.odd_iff.mpr (by omega : A%2=1))
    odd (t:=t) rfl (by omega) room sol
  refine ⟨n,a,t,⟨le,split,Nat.odd_iff.mpr (by omega),odd,eq,a8,block⟩,?_⟩
  intro more
  exact ⟨by omega,by omega,nast_fit size three (by omega)⟩

theorem nast_nonmultiple (H : Sweetpea e d j h u g m q) (dv : 2^w∣d+A)
    (size : A≤2^p) (early : 2*w<u) (avoid : ¬15∣A) : 3*w≤3*p+2*m := by
  by_contra! deep
  obtain ⟨_,_,_,D,_⟩ := nast_data H dv size early deep
  exact avoid D.digits.common

theorem nast_height (bad : PoppyBad e d) (dv : 2^w∣d+A)
    (size : A≤2^p) (early : 2*w<e-2*bayWidth d) (avoid : ¬15∣A) :
    3*w≤3*p+(e-2*bayWidth d)+(e+4-4*bayHeight d) := by
  obtain ⟨m,q,H⟩ := sweetpea_data bad (by omega)
  have := H.scale
  have := nast_nonmultiple H dv size early avoid
  omega

#print axioms nast_data
#print axioms nast_nonmultiple
#print axioms nast_height

end FiveSeedForest
