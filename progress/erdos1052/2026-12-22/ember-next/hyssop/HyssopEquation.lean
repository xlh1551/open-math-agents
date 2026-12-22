import HyssopRange

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hyssop_equation (H : GingerRecord e d j h u g m q k)
    (form : e+c=2^a) (range : u=a+r) (eq : k+t=2^r) :
    ((e%8=1 ∨ e%8=7) ∧ 2^((u+3)/2)+q=2^a*t+c*k+3) ∨
    ((e%8=3 ∨ e%8=5) ∧ q=2^a*t+c*k+3+2^((u+3)/2)) := by
  have key : 2^u=e*k+c*k+2^a*t := by
    rw [←add_mul,form,←mul_add,eq,←pow_add,range]
  rcases H.witness.eq with ⟨x,y⟩|⟨x,y⟩
  · exact Or.inl ⟨x,by omega⟩
  exact Or.inr ⟨x,by omega⟩

theorem hyssop_mod (H : GingerRecord e d j h u g m q k)
    (form : e+c=2^a) (range : u=a+r) (hi : r+3≤a) (eq : k+t=2^r) :
    q+c*t ≡ 3 [MOD 2^r] := by
  have va : 2^r∣2^a*t := dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) t
  have vb : 2^r∣2^((u+3)/2) := pow_dvd_pow 2 (by omega)
  have vc : 2^r∣c*k+c*t := by rw [←mul_add,eq];exact dvd_mul_left _ _
  have key : 2^a*t+(c*k+c*t)+3 ≡ 3 [MOD 2^r] :=
    Nat.add_modEq_right_iff.mpr (dvd_add va vc)
  rcases hyssop_equation H form range eq with ⟨_,x⟩|⟨_,x⟩
  · apply Nat.ModEq.add_left_cancel' (2^((u+3)/2))
    rw [show 2^((u+3)/2)+(q+c*t)=2^a*t+(c*k+c*t)+3 by omega]
    exact key.trans (Nat.add_modEq_right_iff.mpr vb).symm
  rw [show q+c*t=2^((u+3)/2)+(2^a*t+(c*k+c*t)+3) by omega]
  exact (Nat.add_modEq_right_iff.mpr vb).trans key

#print axioms hyssop_equation
#print axioms hyssop_mod

end FiveSeedForest
