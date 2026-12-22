import IrisWord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- The terminal norm after removing the smaller common power of two.
The variable a is the one with the larger coefficient. -/
structure IrisTerminal (u q m a b t : ℕ) : Prop where
  ap : 0<a
  bp : 0<b
  tp : 0<t
  link : 1+a*b=2^m*t
  norm : q*t=2^(u-2*m)*a^2+b^2

theorem iris_terminal {x y z : ℤ} (S : RoseState u q w x y)
    (wu : w≤u) (oq : Odd q) (step : (q:ℤ)*x-y=(2:ℤ)^w*z)
    (xp : 0<x) (zp : 0<z) :
    ∃t, (w≤u-w ∧ IrisTerminal u q w x.natAbs z.natAbs t) ∨
         (u-w≤w ∧ IrisTerminal u q (u-w) z.natAbs x.natAbs t) := by
  let m := min w (u-w)
  obtain ⟨T,tp,eq,norm⟩ := thyme_terminal S wu oq step (m:=m) (min_le_left _ _) (min_le_right _ _)
  have cast : ((x.natAbs:ℤ))=x := by rw [Int.natCast_natAbs,abs_of_pos xp]
  have cast' : ((z.natAbs:ℤ))=z := by rw [Int.natCast_natAbs,abs_of_pos zp]
  have ct : ((T.natAbs:ℤ))=T := by rw [Int.natCast_natAbs,abs_of_pos tp]
  have le : 1+x.natAbs*z.natAbs=2^m*T.natAbs := by
    rw [←cast,←cast',←ct] at eq
    exact_mod_cast eq
  have ne : q*T.natAbs=2^(u-w-m)*x.natAbs^2+2^(w-m)*z.natAbs^2 := by
    rw [←cast,←cast',←ct] at norm
    exact_mod_cast norm
  have ax := Int.natAbs_pos.mpr xp.ne'
  have az := Int.natAbs_pos.mpr zp.ne'
  have atp := Int.natAbs_pos.mpr tp.ne'
  refine ⟨T.natAbs,?_⟩
  rcases le_total w (u-w) with h|h
  · rw [show m=w by exact min_eq_left h] at le ne
    rw [show u-w-w=u-2*w by omega,Nat.sub_self,pow_zero,one_mul] at ne
    exact Or.inl ⟨h,ax,az,atp,le,ne⟩
  rw [show m=u-w by exact min_eq_right h] at le ne
  rw [show w-(u-w)=u-2*(u-w) by omega,Nat.sub_self,pow_zero,one_mul,add_comm] at ne
  rw [mul_comm x.natAbs] at le
  exact Or.inr ⟨h,az,ax,atp,le,ne⟩

#print axioms iris_terminal

end FiveSeedForest
