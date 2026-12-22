import QueenflowerPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α δ : ℤ} {S : ℕ → Finset ℕ}

theorem queenflower_equation (H : GingerRecord e d j h u g m q k)
    (split : u=2*w+t) : (q:ℤ) ≡ 3-e*k [ZMOD 2^w] := by
  obtain ⟨_,_,X,xv,val⟩ := kale_ginger H
  have dv : (2:ℤ)^w∣X := by
    rw [Int.natAbs_dvd_natAbs.symm,Int.natAbs_pow,show (2:ℤ).natAbs=2 by decide,xv]
    exact pow_dvd_pow _ (by omega)
  push_cast at val
  apply Int.modEq_iff_dvd.mpr
  rw [show 3-(e:ℤ)*k-q=X-2^u by omega]
  exact dvd_sub dv (pow_dvd_pow _ (by omega))

theorem queenflower_multiplier (bad : PoppyBad e d) (ep : e.Prime) :
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    let g := e+4-4*h
    ∃ m q k, GingerRecord e d j h u g m q k ∧
      ∀ (w t L : ℕ) (P δ : ℤ), u=2*w+t → Odd P → P.natAbs≤2^L → δ.natAbs≤2^L →
      P*(3-e*k) ≡ δ [ZMOD 2^w] →
      324*Nat.log 2 (w/(g+t+1))≤16888+295*(L+5) := by
  obtain ⟨m,q,k,H,all⟩ := queenflower_prime bad ep
  refine ⟨m,q,k,H,?_⟩
  intro w t L P δ split op ps size md
  exact all w t L P δ split op ps size (((queenflower_equation H split).mul_left P).trans md)

#print axioms queenflower_equation
#print axioms queenflower_multiplier

end FiveSeedForest
