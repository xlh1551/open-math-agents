import YellowbellsLow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem ybl_order (large : 2^42<q) (ou : u%2=1) (ot : t%2=1)
    (du : u≤39) (dt : t≤35) (s : ℕ) :
    uroRight s t u 1<uroLeft s t u q ∧ uroLeft s t u q≤uroRight s t u 1+q := by
  have hu := Nat.pow_le_pow_right (by decide : 0<2) du
  have ht := Nat.pow_le_pow_right (by decide : 0<2) dt
  have ff := vls_cross ou ot
  have hp : 0<2^u := by positivity
  have ht' : 0<2^t := by positivity
  have hf : 0<2^(t/2+(u+3)/2) := by positivity
  unfold uroLeft uroRight
  simp only [mul_one]
  split <;> omega

theorem ybl_exclude (low : PeonyLower e d j h u q)
    (legal : Ivy (d-1)) (res : d%8=1) (ou : u%2=1) (room : 82≤j) (large : 2^42<q)
    (ot : t%2=1) (cap : t≤6) (s : ℕ) : uroLeft s t u q≠uroRight s t u 1 := by
  by_cases du : u≤39
  · exact (ybl_order large ou ot du (by omega) s).1.ne'
  intro eq
  have pw (b : ℕ) (big : 11≤b) : 2^b ≡ 0 [MOD 2048] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ big)
  have top := (pw u (by omega)).add_left 1
  have cross := pw (t/2+(u+3)/2) (by omega)
  rw [add_zero] at top
  have hit : q ≡ 1+2^t [MOD 2048] := by
    unfold uroLeft uroRight at eq
    simp only [mul_one] at eq
    split at eq
    · have lhs := cross.symm.add_right q
      rw [zero_add,eq] at lhs
      exact lhs.trans (top.add_right _)
    rw [eq]
    simpa only [add_zero] using (top.add_right (2^t)).add cross
  have prod := low.main.of_dvd (show 2048∣2^j from pow_dvd_pow 2 (show 11≤j by omega))
  have one := ((pw u (by omega)).mul_right (d^2)).add_right 1
  rw [zero_mul,zero_add] at one
  exact ybl_bits legal res ot cap ((hit.symm.mul_left d).trans (prod.symm.trans one))

#print axioms ybl_order
#print axioms ybl_exclude

end FiveSeedForest
