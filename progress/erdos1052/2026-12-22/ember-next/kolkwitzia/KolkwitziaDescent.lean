import KolkwitziaShrink

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P Q : ℕ → ℕ}

theorem kol_descend (H : KolWords e d N P Q) (size : 8*(N+2)≤e)
    (height : N+2≤bayHeight d) (rp : 0<r) (rd : 1260∣r) (align : 1260∣b)
    (limit : b+65000000000*r≤N) (prior : 2^(60000000000*r)∣P b)
    (inv : KolInv (Q b) r) (lo : KolSpan P Q b r)
    (stop : b+r=N ∨ (b+r+60≤N ∧ KolStep Q P (b+r))) : KolResult N := by
  induction r using Nat.strong_induction_on generalizing b with
  | h r ih =>
    have lr := Nat.le_of_dvd rp rd
    have fl := (stop.resolve_left (by omega)).2
    have pad : 2^60∣Q (b+r) := by
      rw [lo.2]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 60≤r)) _
    obtain ⟨c,cp,cd,room,hi,flip⟩ :=
      kol_run (kol_swap H) (dvd_add align rd) (by omega) pad fl
    by_cases wide : 60000000000*r≤c
    · exact kol_wide H size limit rp wide room prior lo hi
    have lc := Nat.le_of_dvd cp cd
    have turn := (flip.resolve_left (by omega)).2
    have step : 1260∣b+r+c := dvd_add (dvd_add align rd) cd
    have tail : 2^60∣P (b+r+c) := by
      rw [hi.2]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 60≤c)) _
    obtain ⟨z,zp,zd,fit,last,next⟩ := kol_run H step (by omega) tail turn
    have lz := Nat.le_of_dvd zp zd
    obtain ⟨shrink,zeros,keep⟩ :=
      kol_shrink H height fit inv (by omega) (by omega) cp (by omega) lo hi last
    have newgap : 2^(60000000000*z)∣P (b+r+c) := by
      rw [hi.2]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 zeros) _
    exact ih z (by omega) zp zd step (by omega) newgap keep last next

#print axioms kol_descend

end FiveSeedForest
