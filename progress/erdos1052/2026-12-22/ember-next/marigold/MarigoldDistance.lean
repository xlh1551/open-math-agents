import MarigoldObstruction

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P X Y α β c : ℤ}

theorem marigold_distance (H : GingerRecord e d j h u g m q k) :
    2^u<2*(e*k) := by
  obtain ⟨small,eq,_⟩ := kale_ginger H
  have := H.far
  have step := Nat.pow_le_pow_right (by decide : 0<2) (by omega : (u+3)/2+2≤u)
  rw [pow_add] at step
  rcases H.witness.eq with ⟨_,hit⟩|⟨_,hit⟩ <;> omega

theorem marigold_tiny (H : GingerRecord e d j h u g m q k)
    (kr : 2*k≤R) (time : w=Nat.log 2 e/2) (sc : u=t+2*w) :
    2^t≤4*R := by
  have cap : e<4*2^(2*w) := by
    have step := Nat.lt_pow_succ_log_self (by decide : 1<2) e
    have high := step.trans_le (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : Nat.log 2 e+1≤2+2*w))
    rwa [pow_add] at high
  have hit := marigold_distance H
  rw [sc,pow_add] at hit
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<2^(2*w))
  nlinarith only [hit,Nat.mul_le_mul cap.le kr]

theorem marigold_signed (H : GingerRecord e d j h u g m q k)
    (odd : A%2=1) (res : (A:ℤ)*e ≡ c [ZMOD 2^(Nat.log 2 e)]) :
    ∃ X P : ℤ, X.natAbs=2^((u+3)/2) ∧ P.natAbs=A ∧
      Odd P ∧ Odd (3*(A:ℤ)-c*k).natAbs ∧
      P*(q+X) ≡ ((3*(A:ℤ)-c*k).natAbs:ℤ) [ZMOD 2^(Nat.log 2 e)] := by
  obtain ⟨_,_,X,xv,val⟩ := kale_ginger H
  have eq := kale_ratio val (by have := H.dist;omega : Nat.log 2 e≤u) res
  have oe : e%2=1 := by rcases H.witness.eq with ⟨a,_⟩|⟨a,_⟩ <;> omega
  have even := (gorse_even H.ek).resolve_right (by omega)
  have two : (2:ℤ)∣c*k := dvd_mul_of_dvd_right (by exact_mod_cast even : (2:ℤ)∣k) _
  have oq : Odd (3*(A:ℤ)-c*k).natAbs := by
    apply Nat.odd_iff.mpr
    omega
  by_cases high : 0≤3*(A:ℤ)-c*k
  · refine ⟨X,A,xv,by simp,Int.odd_iff.mpr (by omega),oq,?_⟩
    rwa [Int.natCast_natAbs,abs_of_nonneg high]
  refine ⟨X,-(A:ℤ),xv,by simp,Int.odd_iff.mpr (by omega),oq,?_⟩
  rw [Int.natCast_natAbs,abs_of_neg (by omega),neg_mul]
  exact eq.neg

#print axioms marigold_distance
#print axioms marigold_tiny
#print axioms marigold_signed

end FiveSeedForest
