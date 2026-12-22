import TuberoseLog

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α δ : ℤ} {S : ℕ → Finset ℕ}

theorem tuberose_multiplier (bad : PoppyBad e d) (ep : e.Prime) :
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    let g := e+4-4*h
    ∃ m q k, GingerRecord e d j h u g m q k ∧
      ∀ (w t L : ℕ) (P δ : ℤ), u=2*w+t → Odd P → P.natAbs≤2^L → δ.natAbs≤2^L →
      P*(3-e*k) ≡ δ [ZMOD 2^w] →
      18*Nat.log 2 (w/(g+t+1))≤840+5*L := by
  obtain ⟨m,q,k,H,_⟩ := dog_prime bad ep
  refine ⟨m,q,k,H,?_⟩
  intro w t L P δ split op ps size md
  exact tuberose_equal bad (queenflower_sweet bad H) split op ps size (((queenflower_equation H split).mul_left P).trans md)

#print axioms tuberose_multiplier

end FiveSeedForest
