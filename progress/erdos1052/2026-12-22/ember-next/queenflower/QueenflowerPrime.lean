import QueenflowerSigned

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α δ : ℤ} {S : ℕ → Finset ℕ}

theorem queenflower_sweet (bad : PoppyBad e d)
    (H : GingerRecord e d (bayWidth d) (bayHeight d) u g m q k) :
    Sweetpea e d (bayWidth d) (bayHeight d) u g m q := by
  have split := H.witness.lower.split
  have grade := H.grade
  obtain ⟨m',q',D⟩ := sweetpea_data bad (by omega)
  rw [show e-2*bayWidth d=u by omega,show e+4-4*bayHeight d=g by omega] at D
  have mq : m'=m := by have := D.scale;have := H.scale;omega
  have qq : q'=q := Nat.eq_of_mul_eq_mul_left (by have := D.lower.big;omega : 0<d)
    (D.lower.first.symm.trans H.witness.lower.first)
  rwa [mq,qq] at D

theorem queenflower_prime (bad : PoppyBad e d) (ep : e.Prime) :
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    let g := e+4-4*h
    ∃ m q k, GingerRecord e d j h u g m q k ∧
      ∀ (w t L : ℕ) (P δ : ℤ), u=2*w+t → Odd P → P.natAbs≤2^L → δ.natAbs≤2^L →
      P*q ≡ δ [ZMOD 2^w] →
      324*Nat.log 2 (w/(g+t+1))≤16888+295*(L+5) := by
  obtain ⟨m,q,k,H,_⟩ := dog_prime bad ep
  exact ⟨m,q,k,H,fun _ _ _ _ _ split op ps size md =>
    queenflower_signed bad (queenflower_sweet bad H) split op ps size md⟩

#print axioms queenflower_sweet
#print axioms queenflower_prime

end FiveSeedForest
