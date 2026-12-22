import KalmiaWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kalmia_three (k : ℕ) (hit : 2^k+x ≡ y [MOD 3])
    (opp : x ≡ y+2^k [MOD 3]) : False := by
  have prod := ((opp.add_left (2^k)).symm.trans hit)
  rw [add_comm y,←add_assoc,←two_mul,←pow_succ'] at prod
  have z : 2^(k+1) ≡ 0 [MOD 3] :=
    Nat.ModEq.add_right_cancel' y (by simpa using prod)
  exact (show ¬3∣2 by decide) (Nat.prime_three.dvd_of_dvd_pow
    (Nat.modEq_zero_iff_dvd.mp z))

theorem kalmia_match (H : KalmiaSide e d j h u q C) (op : Odd p) (orr : Odd r)
    (fac : e=p*r) (dm : d ≡ 1 [MOD 3]) :
    (2^(r/2+(u+3)/2)+q=1+2^u+2^r*C → p%4=1) ∧
    (q=1+2^u+2^r*C+2^(r/2+(u+3)/2) → p%4=3) := by
  have := Nat.odd_iff.mp op
  constructor
  · intro eq
    by_contra ne
    have neg := kalmia_neg H op orr fac dm (jade_three (e:=p) (by omega))
    exact kalmia_three _ (by rw [eq]) neg
  intro eq
  by_contra ne
  have sign : 2^(p/2) ≡ 1 [MOD 3] := by
    rw [show p/2=2*(p/4) by omega,pow_mul]
    simpa only [one_pow] using (show 2^2 ≡ 1 [MOD 3] by decide).pow (p/4)
  exact kalmia_three _ (kalmia_pos H op orr fac dm sign) (by rw [eq])

#print axioms kalmia_three
#print axioms kalmia_match

end FiveSeedForest
