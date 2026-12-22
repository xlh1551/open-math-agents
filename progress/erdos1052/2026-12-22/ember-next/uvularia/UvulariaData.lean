import UvulariaRadius

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {c X Δ : ℤ}

theorem uvularia_data (H : GingerRecord e d j h u g m q k)
    (gp : 3≤g) (rep : (A:ℤ)*e=C*2^a+c) (co : c.natAbs≤2^L)
    (ap : 2≤a) (la : L<a) (ac : A≤2^L) (oc : Odd C) (split : u=a+r)
    (rp : 2≤r) (size : B=max (2*L+r) (L+m)) (wa : w≤a) (wr : w≤r) :
    a≤B+1 ∧ ∃ Δ : ℤ, Δ.natAbs<2^(B+3-a) ∧
      ((A*C:ℕ):ℤ)*q ≡ 3*((A*C:ℕ):ℤ)+c*Δ [ZMOD 2^w] := by
  have scale := H.scale
  let Δ := (A:ℤ)*2^r-C*k
  obtain ⟨_,_,X,xv,val⟩ := kale_ginger H
  have id := uvularia_identity val rep split (show Δ=A*2^r-C*k from rfl)
  have xc : X.natAbs≤2^m := by
    rw [xv]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have cap := uvularia_size oc.pos (uvularia_low oc.pos ap la rep co) id co ac H.upper xc
    (by omega) (by omega : L+m≤B) (by omega)
  obtain ⟨le,bd⟩ := sundew_distance ap le_rfl (uvularia_even H oc rp) cap
  exact ⟨le,Δ,bd,uvularia_residue id rep xv wa wr (by omega)⟩

#print axioms uvularia_data

end FiveSeedForest
