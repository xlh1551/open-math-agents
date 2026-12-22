import NerineBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nerine_shape (ou : u%2=1) (v : ℕ) (eq : u+1=2*v) :
    2^((u+3)/2)≤2*2^u ∧ 4∣2^((u+3)/2) ∧
    2^((u+3)/2) ≡ 2*2^u [MOD 8] ∧
    (2^((u+3)/2)+q=1+2^u+2*2^u → q=2^u+(2^v-1)^2) := by
  have le := Nat.pow_le_pow_right (by decide : 0<2) (show (u+3)/2≤u+1 by omega)
  rw [pow_succ'] at le
  refine ⟨le,pow_dvd_pow 2 (show 2≤(u+3)/2 by omega),?_,?_⟩
  · by_cases low : u=1
    · rw [low];decide
    have a : 8∣2^u := pow_dvd_pow 2 (show 3≤u by omega)
    have b : 8∣2^((u+3)/2) := pow_dvd_pow 2 (show 3≤(u+3)/2 by omega)
    unfold Nat.ModEq
    omega
  intro m
  have pw : 2*2^u=(2^v)^2 := by rw [←pow_succ',eq,mul_comm 2 v,pow_mul]
  rw [show (u+3)/2=v+1 by omega,pow_succ'] at m
  have add : 2^v-1+1=2^v := Nat.sub_add_cancel (show 1≤2^v from (show 0<2^v by positivity))
  nlinarith only [m,pw,add,congrArg (· ^ 2) add]

theorem nerine_upper (H : NettleUpper e d f x j h q) (legal : Ivy (d-1))
    (ee : e%8=1) (oh : h%2=1) (ux : u=j-x) (ou : u%2=1)
    (room : u+3≤j) (sc : 2*k+4*h=e+u)
    (lo : 2^k<q) (hi : q≤2^(k+2)) :
    2^((u+3)/2)+q≠1+2^u+2*2^u := by
  intro eq
  let v := (u+1)/2
  have form := (nerine_shape (q:=q) ou v (by unfold v;omega)).2.2.2 eq
  have res : v%4=1 := by
    by_cases low : v=1
    · omega
    rw [ux] at form
    have := lantana_upper H legal form (by unfold v;omega) (by unfold v;omega) (by unfold v;omega)
    unfold v at *
    omega
  have v2 : 2^((u+3)/2)≤2*2^u := (nerine_shape (q:=q) ou v (by unfold v;omega)).1
  have a := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (show 2^u<2^(k+2) by omega)
  have b := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (show 2^k<2^(u+2) by
      rw [pow_add]
      have nn : 0<2^((u+3)/2) := by positivity
      have : 1<2^u := one_lt_pow₀ (by decide) (by omega)
      omega)
  unfold v at res
  omega

#print axioms nerine_shape
#print axioms nerine_upper

end FiveSeedForest
