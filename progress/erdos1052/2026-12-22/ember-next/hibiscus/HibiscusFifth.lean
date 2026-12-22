import HibiscusHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_fifth {δ T : ℕ} (H : NettleUpper e d f a j h q)
    (odd : Odd e) (res : d%3=1) (eq : f=2^a+δ) (pos : 0<δ)
    (od : Odd δ) (cap : δ<2^T) (lo : 4*a<e) (hi : e≤5*a) :
    a<5*T := by
  by_contra! no
  have dv := dvd_mul_of_dvd_right (nettle_fourth H eq lo.le le_rfl) (2^(5*a-e))
  rw [Nat.sub_self,pow_zero,mul_add,mul_one,←mul_assoc,←pow_add,
    show 5*a-e+(e-4*a)=a by omega] at dv
  have dv' : f∣2^a*δ^4+δ^5 := by rw [pow_succ δ 4,mul_comm (δ^4),←add_mul,←eq];exact dvd_mul_right _ _
  have md := Nat.ModEq.add_left_cancel' (2^a*δ^4)
    ((Nat.modEq_zero_iff_dvd.mpr dv).trans (Nat.modEq_zero_iff_dvd.mpr dv').symm)
  have size : δ^5<f := by
    have cmp := Nat.pow_lt_pow_left cap (by decide : (5:ℕ)≠0)
    rw [←pow_mul,mul_comm T] at cmp
    have := Nat.pow_le_pow_right (by decide : 0<2) no
    omega
  have other : 2^(5*a-e)<f := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 5*a-e≤a by omega)
    omega
  change 2^(5*a-e)%f=δ^5%f at md
  rw [Nat.mod_eq_of_lt other,Nat.mod_eq_of_lt size] at md
  have exact5 : e=5*a := by
    by_contra bad
    have := dvd_pow_self 2 (show 5*a-e≠0 by omega)
    have := Nat.odd_iff.mp (show Odd (δ^5) from od.pow)
    omega
  rw [←exact5,Nat.sub_self,pow_zero] at md
  have small := Nat.pow_le_pow_right pos (show 1≤5 by decide)
  rw [pow_one] at small
  have one : δ=1 := by omega
  have split := H.split
  exact ulex_fifth (Or.inl odd) res H.below
    ⟨a,by omega,exact5,Or.inr ⟨by omega,by rw [one] at eq;rw [←eq];exact H.df⟩⟩

#print axioms hibiscus_fifth

end FiveSeedForest
