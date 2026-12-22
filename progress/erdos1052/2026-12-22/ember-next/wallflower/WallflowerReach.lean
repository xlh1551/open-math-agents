import WallflowerSearch

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem wall_reach (start : wallCheck k=true) (path : Ivy y) (nz : 0<y)
    (ht : 2^i≤2*y+1) (size : y<2^i) (le : i≤k)
    (ok : ∀ j, j ≤ i → wallSafe k (y/2^j+1)=true) :
    wallWalk k (k-i) y=true := by
  induction path generalizing i with
  | zero => omega
  | @even y legal ih =>
    cases i with
    | zero => rw [pow_zero] at size;omega
    | succ i =>
      rw [pow_succ] at ht size
      have clean : ∀ j, j ≤ i → wallSafe k (y/2^j+1)=true := by
        intro j cut
        have := ok (j+1) (by omega)
        rwa [pow_succ',←Nat.div_div_eq_div_mul,show 2*y/2=y by omega] at this
      have parent := ih (by omega) (by omega : 2^i≤2*y+1) (by omega) (by omega) clean
      have safe := clean 0 (by omega)
      rw [pow_zero,Nat.div_one] at safe
      rw [show k-i=k-(i+1)+1 by omega,wallWalk,safe] at parent
      simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true] at parent
      exact parent.1
  | @ones y legal ih =>
    have high : 4 ≤ i := by
      by_contra! sm
      have lim := Nat.pow_le_pow_right (by decide : 0<2) (show i≤3 by omega)
      norm_num at lim
      omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' high
    rw [pow_add,show (2:ℕ)^4=16 by decide] at ht size
    by_cases stop : y=0
    · subst y
      have eq : i=0 := by
        by_contra! pos
        have := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ i by omega)
        omega
      subst i
      exact start
    have clean : ∀ j, j ≤ i → wallSafe k (y/2^j+1)=true := by
      intro j cut
      have := ok (4+j) (by omega)
      rwa [pow_add,←Nat.div_div_eq_div_mul,show (16*y+15)/2^4=y by omega] at this
    have parent := ih (by omega) (by omega : 2^i≤2*y+1) (by omega) (by omega) clean
    have safe := clean 0 (by omega)
    rw [pow_zero,Nat.div_one] at safe
    rw [show k-i=k-(i+4)+3+1 by omega,wallWalk,safe] at parent
    simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_false (by omega :
      ¬k-(i+4)+3<3),Nat.add_sub_cancel] at parent
    exact parent.2

#print axioms wall_reach

end FiveSeedForest
