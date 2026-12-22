import JaborosaIsolate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jb_small (hi : 2^u*X^2<2^F) (first : F≤u+2*m)
    (second : F+4*m+2≤3*u) (time : l=min (m+1) (u-2*m)) :
    2*X<2^l := by
  have le : F+2≤u+l*2 := by omega
  by_contra! no
  have h := Nat.pow_le_pow_left no 2
  rw [←pow_mul,mul_pow] at h
  have step := Nat.mul_le_mul_left (2^u) h
  rw [←pow_add] at step
  have low := (Nat.pow_le_pow_right (by decide : 0<2) le).trans step
  rw [pow_add 2 F] at low
  nlinarith only [low,hi]

variable {J : ℕ}

theorem jb_phase (H : HbTerminal u g q n w m J A C a b T)
    (split : e=2*(n*u+w)+u) (large : 2*g<u) (near : (4*e+u)*g≤3*u^2)
    (mid : u≤4*m) (big : 3≤m) (legal : Ivy (d-1)) (dp : 0<d)
    (oq : Odd q) (inv : q*d ≡ 1 [MOD 2^u]) : u≤3*m+2 ∧ (T*a^2)%15=1 := by
  obtain ⟨first,second⟩ := jb_caps H split large near mid rfl
  have small := jb_small (jb_size H rfl) first second rfl
  constructor
  · by_contra! no
    have low := iris_obstruction H.raw legal dp oq inv big (by omega)
    have upper := Nat.pow_le_pow_right (by decide : 0<2) (min_le_left (m+1) (u-2*m))
    rw [pow_succ'] at upper
    omega
  have ap := H.raw.ap
  have tp := H.raw.tp
  have fp : 0<T*a^2 := by positivity
  have hit : d-1 ≡ T*a^2-1 [MOD 2^(min (m+1) (u-2*m))] := by
    apply Nat.ModEq.add_left_cancel' 1
    rw [Nat.add_sub_of_le dp,Nat.add_sub_of_le fp]
    exact jb_residue H.raw (by omega) oq inv rfl
  have eq := jb_isolate legal hit (by omega)
  omega

#print axioms jb_small
#print axioms jb_phase

end FiveSeedForest
