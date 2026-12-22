import MyrtleEven

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem myrtle_size (ou : u%2=1) (gg : 6≤g) (eg : g%2=0)
    (ct : C=2^c) (cu : c≤u) (tt : (2^g)^2≤2*p) (cp : C*2^g≤2*p) :
    let T := 2^g
    let B := 2^u
    let X := 2^(g/2+(u+3)/2)
    let A := 2^(min c g)
    4≤T ∧ g≤T ∧ 4∣T ∧ 4∣X ∧ X≤B*T ∧ X^2=8*B*T ∧
    2*C≤p ∧ A∣T ∧ A∣C ∧ 2*A∣X ∧ C*T^2≤2*A*p := by
  intro T B X A
  have tp : 4≤T := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤g by omega)
  have lift : C*T^2≤2*A*p := by
    rcases le_total c g with lo|hi
    · have eq : A=C := by unfold A;rw [min_eq_left lo,ct]
      rw [eq]
      nlinarith only [Nat.mul_le_mul_left C (show T^2≤2*p from tt)]
    have eq : A=T := by unfold A;rw [min_eq_right hi]
    rw [eq]
    nlinarith only [Nat.mul_le_mul_right T (show C*T≤2*p from cp)]
  refine ⟨tp,(Nat.lt_two_pow_self (n:=g)).le,pow_dvd_pow 2 (show 2≤g by omega),
    pow_dvd_pow 2 (show 2≤g/2+(u+3)/2 by omega),?_,?_,?_,
    pow_dvd_pow 2 (min_le_right ..),?_,?_,lift⟩
  · unfold B T
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  · unfold X B T
    rw [←pow_mul,show (8:ℕ)=2^3 by decide,←pow_add,←pow_add]
    congr 1
    omega
  · have := Nat.mul_le_mul_left C tp
    change C*T≤2*p at cp
    omega
  · rw [ct];exact pow_dvd_pow 2 (min_le_left ..)
  · unfold A
    rw [←pow_succ']
    exact pow_dvd_pow 2 (by omega)

theorem myrtle_window (ou : u%2=1) (eg : g%2=0)
    (tt : 2^(2*g)≤2*p) (bt : 2^(u+g)≤2*p) :
    2^u*(2^g)^3≤2*p^2 := by
  have h : 2^(u+3*g+1)≤(2*p)*(2*p) := by
    rcases lt_or_ge u g with lo|hi
    · apply le_trans _ (Nat.mul_le_mul tt tt)
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply le_trans _ (Nat.mul_le_mul bt bt)
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at h
  rw [←pow_mul,←pow_add,mul_comm g 3]
  nlinarith only [h]

#print axioms myrtle_size
#print axioms myrtle_window

end FiveSeedForest
