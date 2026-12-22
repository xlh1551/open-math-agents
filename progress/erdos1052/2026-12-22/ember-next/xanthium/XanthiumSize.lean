import XanthiumApply

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem xanthium_size (ap : B+1≤a) (cm : c≤B) (amp : 1≤A)
    (form : e+c=A*2^a) (dist : Nat.log 2 e+3≤u) :
    2^(a-1)≤e ∧ a≤e ∧ a≤u ∧ A≤2^(u-a) := by
  have bound := Nat.pow_le_pow_right (by decide : 0<2) (show B≤a-1 by omega)
  have big := Nat.lt_two_pow_self (n:=B)
  have both : 2^(a-1)*2=2^a := by rw [←pow_succ,show a-1+1=a by omega]
  have ab := Nat.le_mul_of_pos_left (2^a) amp
  have low : 2^(a-1)≤e := by omega
  have aux := Nat.le_log_of_pow_le (by decide : 1<2) low
  have au : a≤u := by omega
  have ae : a≤e := by have := Nat.lt_two_pow_self (n:=a-1);omega
  refine ⟨low,ae,au,?_⟩
  have close := Nat.lt_pow_succ_log_self (by decide : 1<2) e
  have cap := Nat.pow_le_pow_right (by decide : 0<2) (show Nat.log 2 e+1+1≤u by omega)
  rw [pow_succ] at cap
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<(2:ℕ)^a)
  rw [←pow_add,Nat.sub_add_cancel au]
  omega

theorem xanthium_cover (cm : c≤B) (km : k≤2^(b+1))
    (eq : P=(B+1)*2^(b+1)+3) : c*k+3≤P ∧ k≤P := by
  have := Nat.mul_le_mul cm km
  rw [Nat.succ_mul] at eq
  omega

#print axioms xanthium_size
#print axioms xanthium_cover

end FiveSeedForest
