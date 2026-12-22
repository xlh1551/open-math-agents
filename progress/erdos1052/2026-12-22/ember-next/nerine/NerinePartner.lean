import NerineShape

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nerine_partner (H : KalmiaSide e d j h u q C) (pp : p.Prime) (op : Odd p)
    (fac : e=p^2) (large : 361≤e) (dv : 120*e∣d-1) :
    2^((u+3)/2)+q ≡ 1+2^u+2*C [MOD 15*p] ∧ q ≡ 1+2^u [MOD 8] := by
  have dp := (kalmia_limit H).1
  have ed : Odd e := by rw [fac,sq];exact op.mul op
  have md : d ≡ 1 [MOD 120*e] := ((Nat.modEq_iff_dvd' dp).mpr dv).symm
  have sub : 15*p∣120*e := mul_dvd_mul (by decide) (by rw [fac,sq];exact dvd_mul_right _ _)
  have sign : 2^(e/2) ≡ 1 [MOD 15*p] := by rw [fac] at large ⊢;exact nerine_sign pp op large
  have main := kalmia_pos H ed (show Odd 1 by decide) (mul_one e).symm (md.of_dvd sub) sign
  norm_num at main
  exact ⟨main,kalmia_eight H ed (by omega) (jade_small_mod dv dp).2.2⟩

theorem nerine_lower (op : Odd p) (ou : u%2=1)
    (md : 2^((u+3)/2)+q ≡ 1+2^u+2*1 [MOD 15*p]) (eight : q ≡ 1+2^u [MOD 8]) :
    30*p≤q ∨ 30*p≤2^u := by
  have vv : 4∣2^((u+3)/2) := pow_dvd_pow 2 (show 2≤(u+3)/2 by omega)
  have vlow : 4≤2^((u+3)/2) := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤(u+3)/2 by omega)
  have vhi : 2^((u+3)/2)≤2^u+3 := by
    by_cases h : u=1
    · rw [h];decide
    exact (Nat.pow_le_pow_right (by decide : 0<2) (show (u+3)/2≤u by omega)).trans (by omega)
  unfold Nat.ModEq at eight
  have hit := nerine_far (b:=1) op md (by unfold Nat.ModEq;omega) (by omega)
  omega

#print axioms nerine_partner
#print axioms nerine_lower

end FiveSeedForest
