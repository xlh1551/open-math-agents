import SundewResidue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {c X Δ : ℤ}

theorem sundew_data (H : GingerRecord e d j h u g m q k)
    (gp : 3≤g) (rep : (e:ℤ)=2^a+c) (co : c.natAbs≤2^L)
    (ap : 2≤a) (low : 2^(a-1)≤e) (split : u=a+r)
    (size : B=max (L+r) m) (wa : w≤a) (wr : w≤r) :
    a≤B+1 ∧ ∃ δ : ℤ, δ.natAbs≤2^(L+B+4-a) ∧ (q:ℤ) ≡ δ [ZMOD 2^w] := by
  have log := Nat.le_log_of_pow_le (by decide : 1<2) low
  have dist := H.dist
  have scale := H.scale
  have rp : 2≤r := by omega
  let Δ := (2:ℤ)^r-k
  obtain ⟨_,_,X,xv,val⟩ := kale_ginger H
  have id := sundew_identity val rep split (show Δ=2^r-k from rfl)
  have xc : X.natAbs≤2^m := by
    rw [xv]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have cap := sundew_size id co H.upper xc (by omega : m≤B) (by omega) (by omega)
  obtain ⟨le,bd⟩ := sundew_distance ap low (sundew_even H rp) cap
  exact ⟨le,_,sundew_radius co bd le,sundew_residue id rep xv wa wr (by omega)⟩

#print axioms sundew_data

end FiveSeedForest
