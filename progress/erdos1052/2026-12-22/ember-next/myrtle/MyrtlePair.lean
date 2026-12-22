import MyrtlePeriod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem myrtle_pair (H : KalmiaSide e d j h u q C)
    (pp : p.Prime) (rp : r.Prime) (op : Odd p) (oq : Odd r)
    (fac : e=p*r) (gap : r=p+g) (dv : d ≡ 1 [MOD e]) :
    q+2^(g/2+(u+3)/2) ≡ 1+2^u+2*C*2^g [MOD p] ∧
    2^g*q+2^(g/2+(u+3)/2) ≡ 2^g*(1+2^u)+2*C [MOD r] := by
  have odd : Odd e := by rw [fac];exact op.mul oq
  have po := Nat.odd_iff.mp op
  have ro := Nat.odd_iff.mp oq
  have half := myrtle_half pp rp op oq fac gap
  obtain ⟨first,second⟩ := myrtle_period op oq fac gap half
  have rel := kalmia_partner H odd dv
  have a := rel.of_dvd (show p∣e by rw [fac];exact dvd_mul_right _ _)
  have b := (rel.of_dvd (show r∣e by rw [fac];exact dvd_mul_left _ _)).mul_left (2^g)
  constructor
  · have aux := (((half.1.symm.mul_right (2^((u+3)/2))).add_right q).trans a).trans
      ((first.mul_right C).add_left (1+2^u))
    rwa [←pow_add,add_comm _ q,mul_right_comm 2 (2^g) C] at aux
  have l : 2^g*(2^(e/2)*2^((u+3)/2)+q)=
      2^g*q+2^(e/2+g/2)*2^(g/2+(u+3)/2) := by
    rw [mul_add,←pow_add 2 (e/2+g/2),show e/2+g/2+(g/2+(u+3)/2)=g+(e/2+(u+3)/2) by omega,
      pow_add 2 g,pow_add 2 (e/2)]
    ring
  have rt : 2^g*(1+2^u+2^e*C)=2^g*(1+2^u)+2^(e+g)*C := by rw [pow_add];ring
  rw [l,rt] at b
  have aux := (((half.2.symm.mul_right (2^(g/2+(u+3)/2))).add_left (2^g*q)).trans b).trans
    ((second.mul_right C).add_left _)
  rwa [one_mul] at aux

#print axioms myrtle_pair

end FiveSeedForest
