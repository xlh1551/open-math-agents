import SpireaUnit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℤ}

theorem spirea_eight (oq : q%8=1) (wp : 3≤w) (md : (q:ℤ) ≡ Q [ZMOD 2^w]) :
    Q%8=1 := by
  have hit := md.of_dvd (pow_dvd_pow _ wp)
  change (q:ℤ)%8=Q%8 at hit
  rw [←hit]
  exact_mod_cast oq

theorem spirea_signed (legal : Ivy (d-1)) (dp : 0<d) (odd : Odd t)
    (main : 2^u*d^2+1 ≡ d*q [MOD 2^j]) (split : u=2*w+t)
    (scale : 2*m=u+g) (upper : q<2^m) (room : 3*w≤j)
    (gap : g+t+3≤w) (oq : q%8=1) (md : (q:ℤ) ≡ Q [ZMOD 2^w]) :
    Odd Q.natAbs ∧ 1<Q.natAbs := by
  have rem := spirea_eight oq (by omega) md
  refine ⟨Nat.odd_iff.mpr (by omega),?_⟩
  by_contra! small
  have eq : Q=1 := by omega
  apply spirea_unit legal dp odd main split scale upper room gap
  apply Int.natCast_modEq_iff.mp
  push_cast
  rwa [eq] at md

#print axioms spirea_eight
#print axioms spirea_signed

end FiveSeedForest
