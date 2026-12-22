import MimosaInverse

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem mim_prime (bad : PoppyBad e d) (ep : e.Prime) :
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    let g := e+4-4*h
    ∃ m q k, GingerRecord e d j h u g m q k ∧
      ∀ A p w : ℕ, 0<A → A≤2^p → w≤(u+3)/2 → 1+A*(e*k) ≡ A*3 [MOD 2^w] →
      min (3*w) (u+w)≤3*p+u+g+1 ∧ (u≤6*p+2*g+1 ∨ 4*w<u+g+4*p) := by
  obtain ⟨m,q,k,H,_⟩ := dog_prime bad ep
  refine ⟨m,q,k,H,?_⟩
  intro A p w ap size cut md
  have far := H.far
  have le : w≤e-2*bayWidth d := by omega
  exact mim_quotient bad (by omega) (iris_inverse H.witness.lower) ap size
    ((mim_equation H.witness.eq le cut).mpr md) le

#print axioms mim_prime

end FiveSeedForest
