import VioletPhase
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem violet_eight (qp : q.Prime) (q2 : q ≠ 2)
    (odd : Odd a) (hit : q ∣ 2 ^ a + 1) : q % 8 = 1 ∨ q % 8 = 3 := by
  let : Fact q.Prime := ⟨qp⟩
  apply (ZMod.exists_sq_eq_neg_two_iff q2).mp
  obtain ⟨k, rfl⟩ := odd
  have v := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at v
  refine ⟨(2 : ZMod q) ^ (k + 1), ?_⟩
  rw [← pow_add]
  rw [show k+1+(k+1) = (2*k+1)+1 by omega, pow_succ]
  linear_combination -2 * v

theorem violet_path (F : NettleForest) (prime : ∀x∈F.nodes,Nat.Prime x)
    (mm : m∈F.nodes) (single : ∀p∈F.leaves,p=m) (big : 1<F.value)
    (odd : Odd e) (dvd : F.value∣2^e+1) : Ivy (F.value-1) := by
  obtain ⟨dm,path⟩ := nettle_path F mm single big
  rcases violet_phase F prime path dm with ok|no
  · exact ok.2
  have := violet_eight (prime _ dm) (by have := F.residue _ dm;omega) odd dvd
  unfold VioletForced at no
  omega

#print axioms violet_eight
#print axioms violet_path

end FiveSeedForest
