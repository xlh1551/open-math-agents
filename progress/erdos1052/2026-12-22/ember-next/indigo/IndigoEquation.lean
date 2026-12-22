import IndigoCRT

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem indigo_log (large : 4≤a) (small : c≤15) (form : 2^a+c=e) : Nat.log 2 e=a := by
  have big : 16≤2^a := Nat.pow_le_pow_right (by decide : 0<2) large
  have := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^a≤e by omega)
  have := (Nat.log_lt_iff_lt_pow (by decide : 1<2) (by omega : e≠0)).mpr
    (show e<2^(a+1) by rw [pow_succ];omega)
  omega

theorem indigo_eq (H : GingerRecord e d j h u g m q k)
    (form : 2^a+c=e) (range : u=a+r) (eq : k+t=2^r) :
    ((e%8=1 ∨ e%8=7) ∧ 2^((u+3)/2)+q+c*k=2^a*t+3) ∨
    ((e%8=3 ∨ e%8=5) ∧ q+c*k=2^a*t+3+2^((u+3)/2)) := by
  have key : 2^u=2^a*k+2^a*t := by rw [←mul_add,eq,←pow_add,range]
  have step : e*k=2^a*k+c*k := by rw [←form,add_mul]
  rcases H.witness.eq with ⟨x,y⟩|⟨x,y⟩
  · exact Or.inl ⟨x,by omega⟩
  exact Or.inr ⟨x,by omega⟩

theorem indigo_mod (H : GingerRecord e d j h u g m q k)
    (form : 2^a+c=e) (range : u=a+r) (hi : r+5≤a) (eq : k+t=2^r) :
    q ≡ 3+c*t [MOD 2^r] := by
  have va : 2^r∣2^a*t := dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) t
  have vb : 2^r∣2^((u+3)/2) := pow_dvd_pow 2 (by omega)
  have vc : 2^r∣c*k+c*t := by rw [←mul_add,eq];exact dvd_mul_left _ _
  apply Nat.ModEq.add_right_cancel' (c*k)
  rw [show 3+c*t+c*k=c*k+c*t+3 by omega]
  apply Nat.ModEq.trans _ (Nat.add_modEq_right_iff.mpr vc).symm
  rcases indigo_eq H form range eq with ⟨_,x⟩|⟨_,x⟩
  · apply Nat.ModEq.add_left_cancel' (2^((u+3)/2))
    rw [←add_assoc,x]
    exact (Nat.add_modEq_right_iff.mpr va).trans (Nat.add_modEq_right_iff.mpr vb).symm
  rw [x,show 2^a*t+3+2^((u+3)/2)=2^a*t+2^((u+3)/2)+3 by omega]
  exact Nat.add_modEq_right_iff.mpr (dvd_add va vb)

#print axioms indigo_log
#print axioms indigo_eq
#print axioms indigo_mod

end FiveSeedForest
