import HawthornElder

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem haw_div (time : u=2*t+1) (dv : (2:ℤ)^k∣R)
    (eq : (q:ℤ)=1+2*(2^t-R)^2) :
    q ≡ 2^u+1 [MOD 2^(k+1+min k (t+1))] := by
  have line : (q:ℤ)-(2^u+1) = 2*R*(R-2^(t+1)) := by
    rw [time,eq,pow_succ (2:ℤ) (2*t),pow_succ (2:ℤ) t,mul_comm 2 t,pow_mul]
    ring
  have dv1 : (2:ℤ)^(k+1)∣2*R := by rw [pow_succ'];exact mul_dvd_mul_left 2 dv
  have dv2 : (2:ℤ)^min k (t+1)∣R-2^(t+1) :=
    dvd_sub ((pow_dvd_pow 2 (min_le_left _ _)).trans dv) (pow_dvd_pow _ (min_le_right _ _))
  symm
  apply Int.natCast_modEq_iff.mp
  rw [Int.modEq_iff_dvd]
  push_cast
  rw [line,pow_add]
  exact mul_dvd_mul dv1 dv2

theorem haw_bound (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (md : q ≡ 2^u+1 [MOD 2^w]) : w+min w u<m := by
  let l := min w (bayWidth d)
  have hit := (glad_match H (show l≤bayWidth d by unfold l;omega)).mpr
    (md.of_dvd (pow_dvd_pow 2 (by unfold l;omega)))
  have lim := glad_bound bad H ((Nat.modEq_iff_dvd' H.lower.big.le).mp hit.symm)
  have big := (quill_facts bad).2.2.1
  have fail := (quill_facts bad).2.2.2.2.1
  have lg := (nerine_growth (by omega : 361≤e)).2
  have gr := H.grade
  have sp := H.lower.split
  have sc := H.scale
  have room := H.room
  unfold l at lim
  omega

#print axioms haw_div
#print axioms haw_bound

end FiveSeedForest
