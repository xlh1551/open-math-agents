import OrchidCode

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem orchid_congruence (H : KalmiaSide e d j h u q C)
    (pp : p.Prime) (op : Odd p) (fac : e=p^2) (large : 361≤e) (dv : 120*e∣d-1)
    (legal : Ivy (d-1)) (oh : h%2=1) (ou : u%2=1)
    (room : u+3≤j) (sc : 2*k+4*h=e+u)
    (lo : 2^k<q) (hi : q≤2^(k+2)) :
    q%2=1 ∧ 2^((u+3)/2)+q≠1+2^u+2*C ∧
    2^((u+3)/2)+q ≡ 1+2^u+2*C [MOD 30*p] := by
  obtain ⟨md,eight⟩ := nerine_partner H pp op fac large dv
  have vv : 4∣2^((u+3)/2) := pow_dvd_pow 2 (show 2≤(u+3)/2 by omega)
  have bb : 2∣2^u := pow_dvd_pow 2 (show 1≤u by omega)
  unfold Nat.ModEq at eight
  have pair : 2^((u+3)/2)+q ≡ 1+2^u+2*C [MOD 2] := by unfold Nat.ModEq;omega
  have cop := Nat.coprime_two_left.mpr ((show Odd (15:ℕ) by decide).mul op)
  have rel := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨pair,md⟩
  rw [←mul_assoc,show (2:ℕ)*15=30 by decide] at rel
  refine ⟨by omega,?_,rel⟩
  rcases H with ⟨one,_⟩|⟨rfl,f,x,ux,W⟩
  · omega
  exact nerine_upper W legal (by rw [fac];exact nerine_eight op) oh ux ou room sc lo hi

theorem orchid_size (fac : e=p^2) (large : 361≤e)
    (width : u≤Nat.log 2 e+3) (kcap : k+2≤Nat.log 2 e)
    (chi : C≤2^u) (hi : q≤2^(k+2)) :
    2^((u+3)/2)+q<30*p^2 ∧ 1+2^u+2*C<30*p^2 := by
  have log := Nat.pow_log_le_self 2 (show e≠0 by omega)
  have b := Nat.pow_le_pow_right (by decide : 0<2) width
  rw [pow_add] at b
  have x := Nat.pow_le_pow_right (by decide : 0<2) kcap
  have y := Nat.pow_le_pow_right (by decide : 0<2) (show (u+3)/2≤u+1 by omega)
  rw [pow_succ] at y
  omega

#print axioms orchid_congruence
#print axioms orchid_size

end FiveSeedForest
