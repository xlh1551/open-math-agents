import KigeliaTest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kgl_cap (le : (t*w)^2≤2^x) (order : x≤y) (stop : 2^y<(t*(a+1))^2) :
    w≤a := by
  by_contra! no
  have step := Nat.pow_le_pow_left (Nat.mul_le_mul_left t (show a+1≤w by omega)) 2
  exact (not_lt_of_ge (step.trans (le.trans (Nat.pow_le_pow_right (by decide : 0<2) order)))) stop

theorem kgl_checked (pos : 0<w) (test : kglClear (p%4096) a b c=true) :
    (w≤a → (p*w)%4096∉kglLow) ∧
    (w≤b → (4096-(p*w)%4096)%4096∉kglLow) ∧
    (w≤c → (p*w)%1024∉kglHigh) := by
  have md : p%4096 ≡ p [MOD 4096] := Nat.mod_mod _ _
  have eq : (p%4096*w)%4096=(p*w)%4096 := md.mul_right w
  have eq' : (p%4096*w)%1024=(p*w)%1024 := by omega
  simp only [kglClear,Bool.and_eq_true,List.all_eq_true] at test
  have pred : w-1+1=w := by omega
  refine ⟨?_,?_,?_⟩
  · intro h m
    have hit := test.1.1 (w-1) (List.mem_range.mpr (by omega))
    rw [pred,eq,kgl_low_hit m] at hit
    contradiction
  · intro h m
    have hit := test.1.2 (w-1) (List.mem_range.mpr (by omega))
    rw [pred,eq,kgl_low_hit m] at hit
    contradiction
  · intro h m
    have hit := test.2 (w-1) (List.mem_range.mpr (by omega))
    rw [pred,eq',kgl_high_hit m] at hit
    contradiction

#print axioms kgl_cap
#print axioms kgl_checked

end FiveSeedForest
