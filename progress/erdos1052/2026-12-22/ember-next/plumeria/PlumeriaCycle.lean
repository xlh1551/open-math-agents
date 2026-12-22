import OrlayaDivisor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem pl_reduce (period : 2^t ≡ 1 [MOD p]) (h : ℕ) :
    2^h ≡ 2^(h%t) [MOD p] := by
  calc
    2^h = 2^(h%t+t*(h/t)) := by rw [Nat.mod_add_div]
    _ = 2^(h%t)*(2^t)^(h/t) := by rw [pow_add,pow_mul]
    _ ≡ 2^(h%t)*1^(h/t) [MOD p] := (period.pow _).mul_left _
    _ = _ := by simp

theorem pl_hit (period : 2^t ≡ 1 [MOD p]) (high : 2≤2^h)
    (hit : 2^i*2^(h%t)+1 ≡ 2^i*2 [MOD p]) : p∣2^i*(2^h-2)+1 := by
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_right_cancel' (2^i*2)
  rw [zero_add,add_right_comm,←mul_add,Nat.sub_add_cancel high]
  exact (((pl_reduce period h).mul_left _).add_right 1).trans hit

theorem pl_test (path : OrPath d j h a) (large : 1<p) (small : p<2^h-1)
    (tp : 0<t) (period : 2^t ≡ 1 [MOD p]) (phase : h%t%r=1)
    (length : b≤a)
    (table : ∀ x : Fin t, x.val%r=1 → x.val=1 ∨
      ∃ i : Fin (b+1), 2^i.val*2^x.val+1 ≡ 2^i.val*2 [MOD p]) : h%t=1 := by
  rcases table ⟨h%t,Nat.mod_lt _ tp⟩ phase with ok|⟨i,hit⟩
  · exact ok
  have prime := (path i.val (by have := i.isLt;omega)).2
  have dv := pl_hit (h:=h) (i:=i.val) period (by omega) hit
  have low := Nat.le_mul_of_pos_left (2^h-2) (by positivity : 0<2^i.val)
  have := (Nat.dvd_prime prime).mp dv
  omega

#print axioms pl_reduce
#print axioms pl_hit
#print axioms pl_test

end FiveSeedForest
