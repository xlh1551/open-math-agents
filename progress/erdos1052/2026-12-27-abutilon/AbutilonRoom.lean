import AbutilonRadius
import AbutilonEven

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem abt_room (ml : 3≤m) (rm : r≤m*p) (tt : t+1=2*k)
    (test : AbtTest m t k r Z C u c) : m<r ∧ 2*2^((u+1)/2)≤p := by
  have hp : 1≤2^((u+1)/2) := Nat.one_le_pow _ _ (by decide)
  have dp : 2≤(2^k)^2 := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1≤k*2 by omega)
  obtain ⟨scale,⟨_,hit⟩|⟨up,_,_,hit⟩⟩ := test
  · have lo := abt_factor tt rfl rfl scale
    exact abt_limit ml hp rm (F:=(2^k)^2+2*2^k*2^m+1) (by omega)
      (lo.trans (Nat.mul_le_mul_right _ (le_max_left _ _))) hit
  have lo := abt_factor tt rfl rfl scale
  have le : 2^((u+1)/2)≤2^u := Nat.pow_le_pow_right (by decide) (by omega)
  rw [up,max_eq_left le] at lo
  exact abt_limit ml hp rm dp lo hit

theorem abt_bound (op : Odd p) (orr : Odd r) (tt : t+1=2*k)
    (dd : D=2^k) (mm : M=2^t) (hh : H=2^((u+1)/2))
    (eq8 : q ≡ 1+2^u [MOD 8]) (eq : M*q+D*H+p*b=M*(1+2^u)+C+p*a)
    (hc : AbtScale m t k C u c) :
    let Y := abtY m D (m*D^2*C:ℕ) (m*D^2*H:ℕ) (abtL m t D C H a b)
    r∣Y.natAbs → Y≠0 → r*(2^c)^m≤Y.natAbs := by
  intro Y div nz
  have cop := ((Nat.coprime_two_right.mpr orr).pow_right c).pow_right m
  apply Nat.le_of_dvd (Int.natAbs_pos.mpr nz)
  apply cop.mul_dvd_of_dvd_of_dvd div
  unfold Y
  rcases hc with rfl|⟨rfl,v,pv,high,cc⟩
  · simp
  obtain ⟨dj,dw,dl⟩ := abt_high op tt dd mm hh eq8 eq pv high cc
  exact abt_div dj dw dl m D

#print axioms abt_room
#print axioms abt_bound

end FiveSeedForest
