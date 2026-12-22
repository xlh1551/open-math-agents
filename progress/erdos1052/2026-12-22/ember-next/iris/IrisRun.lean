import IrisEnergy

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {x y z : ℤ}

theorem iris_run (H : RoseState u q j x (-1)) (xp : 0<x)
    (qp : 0<(q:ℤ)) (low : 9*(2:ℤ)^u≤2*(q:ℤ)^2) (high : 4*(q:ℤ)^2≤25*2^u)
    (up : 0<u) (nv : n*u≤j) :
    ∃X Y : ℤ,RoseState u q (j-n*u) X Y ∧
      (q:ℤ)^n*Y ≡ -1 [ZMOD (2:ℤ)^u] ∧ 0<X ∧ -1≤Y ∧
      2*(q:ℤ)*Y≤3*2^u*X ∧
      (5*2^u*X-(q:ℤ)*Y)^2≤4^n*(25*2^u*q*2^(j-n*u)) := by
  induction n with
  | zero =>
    rw [zero_mul,Nat.sub_zero]
    refine ⟨x,-1,H,by simp,xp,le_rfl,?_,by simpa using iris_start H xp high⟩
    have : 0<(3:ℤ)*2^u*x := by positivity
    linarith only [this,qp]
  | succ n ih =>
    rw [Nat.succ_mul] at nv
    obtain ⟨X,Y,S,rev,xpos,ypos,cone,ls⟩ := ih (by omega)
    have ur : u≤j-n*u := by omega
    have dv := rose_div S
    rw [min_eq_right ur] at dv
    obtain ⟨Z,id⟩ := dv
    obtain ⟨zp,zc,sz⟩ := iris_energy (by positivity) qp low high xpos ypos cone id
    rw [Nat.succ_mul,show j-(n*u+u)=j-n*u-u by omega]
    refine ⟨Z,X,rose_step S up ur id,?_,zp,by omega,zc,?_⟩
    · rw [pow_succ,mul_assoc]
      apply Int.ModEq.trans _ rev
      apply Int.ModEq.mul_left
      apply Int.modEq_iff_dvd.mpr
      rw [show Y-(q:ℤ)*X= -(2^u*Z) by linarith only [id]]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℤ)<2^u)
    apply sz.trans
    apply (mul_le_mul_of_nonneg_left ls (by decide : (0:ℤ)≤4)).trans_eq
    rw [pow_succ' (4:ℤ),mul_left_comm (2^u) (4*4^n),mul_left_comm (2^u) (25*2^u*(q:ℤ)),
      ←pow_add,Nat.add_sub_of_le ur]
    ring

#print axioms iris_run

end FiveSeedForest
