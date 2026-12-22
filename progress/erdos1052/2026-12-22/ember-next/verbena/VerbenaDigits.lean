import VerbenaBoth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem verbena_digits {I : ℕ} (H : Sweetpea e d j h u g m q)
    (T : Tamarisk d j u q w A n X v L Y) (ap : 0<A) (nj : n≤j)
    (mn : M≤n) (mb : M≤b+v) (mw : M≤64)
    (inv : A*I ≡ 1 [MOD 2^64]) (hit : X ≡ x [MOD 2^b]) :
    yuccaBits M ((A^3-1+2^v*I*x^2)%2^M)=true := by
  have am : A ≡ d [MOD 2^M] := by
    apply (Nat.modEq_iff_dvd' (by have := T.split;omega : A≤d)).mpr
    rw [T.split,Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 mn) _
  have dm := (thistle_square H.lower.below (mn.trans nj)).trans (am.symm.pow 2)
  have sq := (hit.pow 2).mul_left' (2^v)
  rw [←pow_add] at sq
  have prod := (dm.mul_left (A^2)).add (sq.of_dvd (pow_dvd_pow 2 (by omega : M≤v+b)))
  rw [←T.id] at prod
  have invm := inv.of_dvd (pow_dvd_pow 2 mw)
  have main := ((am.mul_right Y).trans prod).mul_left I
  rw [show I*(A*Y)=A*I*Y by ring,
      show I*(A^2*A^2+2^v*x^2)=A*I*A^3+2^v*I*x^2 by ring] at main
  have eq := ((invm.symm.mul_right Y).trans main).trans
    ((invm.mul_right (A^3)).add_right _)
  rw [one_mul,one_mul] at eq
  have res : Y-1 ≡ A^3-1+2^v*I*x^2 [MOD 2^M] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel T.oy.pos,add_right_comm,
      Nat.sub_add_cancel (Nat.one_le_pow _ _ ap)]
    exact eq
  have same : (Y-1)%2^M=(A^3-1+2^v*I*x^2)%2^M := res
  rw [←same]
  exact yucca_bits (ivy_base T.legal M)

#print axioms verbena_digits

end FiveSeedForest
