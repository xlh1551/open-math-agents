import AcaciaNorm

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem acacia_square_gap {X P T : ℤ} (pp : 0<P) (tp : 0<T)
    (eq : X^2+4*P=4*T^2+1) : T≤P := by
  have left : X<2*T := by
    by_contra! h
    nlinarith only [eq,show 1≤P by omega,mul_nonneg (sub_nonneg.mpr h) (show 0≤X+2*T by omega)]
  have right : -X<2*T := by
    by_contra! h
    nlinarith only [eq,show 1≤P by omega,mul_nonneg (sub_nonneg.mpr h) (show 0≤-X+2*T by omega)]
  nlinarith only [eq,mul_nonneg (show 0≤2*T-1-X by omega) (show 0≤2*T-1+X by omega)]

theorem acacia_unit (other : 1<f) (large : 2≤u)
    (eq : 2^u*elmDistance f (2^a)^2+1=f) : a=u := by
  have size : 4≤2^u := Nat.pow_le_pow_right (by decide : 0<2) large
  have ap : 0<a := by
    by_contra! bad
    have h : elmDistance f (2^a)=f-1 := by unfold elmDistance;rw [show a=0 by omega,pow_zero];omega
    rw [h] at eq
    have le : f-1≤(f-1)^2 := by nlinarith [show 1≤f-1 by omega]
    have := Nat.mul_le_mul_right ((f-1)^2) size
    omega
  have od : Odd ((2:ℤ)^a-f) := by
    have ev := dvd_pow_self (2:ℤ) (by omega : a≠0)
    have even : (2:ℤ)∣(f:ℤ)-1 := by
      have hc : (2:ℤ)^u*(elmDistance f (2^a):ℤ)^2+1=f := by exact_mod_cast eq
      rw [←hc,add_sub_cancel_right]
      exact dvd_mul_of_dvd_left (dvd_pow_self (2:ℤ) (by omega : u≠0)) _
    exact Int.odd_iff.mpr (by omega)
  obtain ⟨_,tail⟩ := (acacia_norm (q:=1) (a:=a) (f:=f) (u:=u) (by simpa using eq) (by omega)).resolve_left
    (by norm_num;omega)
  obtain ⟨low,t,ht⟩ := acacia_parity od large tail
  have sq : (elmDistance f (2^a):ℤ)^2+2*f*(2:ℤ)^a=(f:ℤ)^2+(2^a)^2 := by
    exact_mod_cast yew_square f (2^a)
  have dist : (elmDistance f (2^a):ℤ)^2=((f:ℤ)-2^a)^2 := by nlinarith only [sq]
  have cast : (2:ℤ)^u*(elmDistance f (2^a):ℤ)^2+1=f := by exact_mod_cast eq
  rw [dist] at cast
  have step : ((2:ℤ)^t)^2=2^a*2^u := by rw [←pow_mul,←pow_add,ht,mul_two]
  have small : (2:ℤ)^t≤2^u := by
    apply acacia_square_gap (X:=2*2^u*((f:ℤ)-2^a)-1) (by positivity) (by positivity)
    rw [step]
    linear_combination 4*2^u*cast
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (show (2:ℕ)^t≤2^u by exact_mod_cast small)
  omega

theorem acacia_control (other : 1<f) (pos : 0<u) (avoid : ¬3∣a+(a+u))
    (eq : 2^u*elmDistance f (2^a)^2+1=f*q) : 2^u≤2*q^2 := by
  rcases acacia_norm eq pos with bound | ⟨rfl,_⟩
  · omega
  rw [mul_one] at eq
  by_cases large : 2≤u
  · have := acacia_unit other large eq
    omega
  rw [show u=1 by omega]
  decide

#print axioms acacia_square_gap
#print axioms acacia_unit
#print axioms acacia_control

end FiveSeedForest
