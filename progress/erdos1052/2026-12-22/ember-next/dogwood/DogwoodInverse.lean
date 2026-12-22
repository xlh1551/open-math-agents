import DogwoodWidth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem dog_inverse (bad : PoppyBad e d) (side : 2*bayWidth d≤e)
    (gap : e+4-4*bayHeight d ≤ e-2*bayWidth d) (inv : q*d ≡ 1 [MOD 2^(e-2*bayWidth d)])
    (md : q ≡ 1 [MOD 2^w]) :
    4*w < (e-2*bayWidth d)+(e+4-4*bayHeight d) := by
  let r := min w (e-2*bayWidth d)
  have hq := md.of_dvd (pow_dvd_pow 2 (show r ≤ w from min_le_left _ _))
  have hi := inv.of_dvd (pow_dvd_pow 2 (show r ≤ e-2*bayWidth d from min_le_right _ _))
  have same := (hq.mul_right d).symm.trans hi
  rw [one_mul] at same
  have hit := dog_unit bad side gap same
  unfold r at hit
  omega

theorem dog_trailing (x : ℕ) : x ≡ 1 [MOD 2^(padicValNat 2 (x-1))] ∨ x=0 := by
  by_cases zero : x=0
  · exact Or.inr zero
  left
  symm
  apply (Nat.modEq_iff_dvd' (by omega : 1≤x)).mpr
  by_cases h : x-1=0
  · rw [h];exact dvd_zero _
  exact (padicValNat_dvd_iff_le h).mpr le_rfl

theorem dog_pair (bad : PoppyBad e d) (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (gap : g≤u) :
    4*padicValNat 2 (d-1)<u+g ∧ 4*padicValNat 2 (q-1)<u+g := by
  have dp := H.lower.big
  have qp := bell_quotient H
  have pos : 0 < 2^m := by positivity
  have grade := H.grade
  have sp := H.lower.split
  have eu : e-2*bayWidth d=u := by omega
  have eg : e+4-4*bayHeight d=g := by omega
  have side : 2*bayWidth d≤e := by omega
  have a := dog_unit bad side (by omega) ((dog_trailing d).resolve_right (by omega))
  have b := dog_inverse bad side (by omega) (q:=q) (by rw [eu];exact iris_inverse H.lower)
    ((dog_trailing q).resolve_right (by omega))
  omega

#print axioms dog_inverse
#print axioms dog_trailing
#print axioms dog_pair

end FiveSeedForest
