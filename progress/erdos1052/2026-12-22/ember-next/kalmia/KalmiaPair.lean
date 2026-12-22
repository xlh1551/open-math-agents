import KalmiaSigns

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kalmia_pos (H : KalmiaSide e d j h u q C)
    (op : Odd p) (orr : Odd r) (fac : e=p*r)
    (dm : d ≡ 1 [MOD L]) (sign : 2^(p/2) ≡ 1 [MOD L]) :
    2^(r/2+(u+3)/2)+q ≡ 1+2^u+2^r*C [MOD L] := by
  have odd : Odd e := by rw [fac];exact op.mul orr
  obtain ⟨half,pow⟩ := kalmia_plus op orr fac sign
  have mid := (kalmia_partner H odd dm).trans ((pow.mul_right C).add_left _)
  rw [pow_add]
  exact ((half.symm.mul_right _).add_right q).trans mid

theorem kalmia_neg (H : KalmiaSide e d j h u q C)
    (op : Odd p) (orr : Odd r) (fac : e=p*r)
    (dm : d ≡ 1 [MOD L]) (sign : 2^(p/2)+1 ≡ 0 [MOD L]) :
    q ≡ 1+2^u+2^r*C+2^(r/2+(u+3)/2) [MOD L] := by
  have odd : Odd e := by rw [fac];exact op.mul orr
  obtain ⟨half,pow⟩ := kalmia_minus op orr fac sign
  have mid := (kalmia_partner H odd dm).trans ((pow.mul_right C).add_left _)
  have left := (half.mul_right (2^((u+3)/2))).add_right q
  rw [add_mul,zero_mul,zero_add,add_right_comm] at left
  rw [pow_add]
  exact left.symm.trans (mid.add_right _)

theorem kalmia_eight (H : KalmiaSide e d j h u q C)
    (odd : Odd e) (large : 6≤e) (dm : d%8=1) : q ≡ 1+2^u [MOD 8] := by
  have rel := kalmia_partner H odd (show d ≡ 1 [MOD 8] from dm)
  have z : 2^(e/2) ≡ 0 [MOD 8] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (show 3≤e/2 by omega))
  have w : 2^e ≡ 0 [MOD 8] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (show 3≤e by omega))
  simpa using (((z.symm.mul_right _).add_right q).trans rel).trans
    ((w.mul_right C).add_left _)

#print axioms kalmia_pos
#print axioms kalmia_neg
#print axioms kalmia_eight

end FiveSeedForest
