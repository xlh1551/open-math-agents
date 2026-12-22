import UlmusQuadratic

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem valerian_collect (F : ℕ → ℕ → ℕ → ℕ → ℕ) (B b : ℕ) :
    ∃ K : ℕ, ∀ A c k r : ℕ, A≤B → c≤B → k≤2^(b+1) → r≤B+b → F A c k r≤K := by
  let S := range (B+1)
  let T := range (2^(b+1)+1)
  let U := range (B+b+1)
  refine ⟨S.sup fun A => S.sup fun c => T.sup fun k => U.sup (F A c k),?_⟩
  intro A c k r a1 c1 k1 r1
  have a2 : A∈S := mem_range.mpr (by omega)
  have c2 : c∈S := mem_range.mpr (by omega)
  have k2 : k∈T := mem_range.mpr (by omega)
  have r2 : r∈U := mem_range.mpr (by omega)
  apply le_trans _ (le_sup (f:=fun x => S.sup fun y => T.sup fun z => U.sup (F x y z)) a2)
  apply le_trans _ (le_sup (f:=fun y => T.sup fun z => U.sup (F A y z)) c2)
  apply le_trans _ (le_sup (f:=fun z => U.sup (F A c z)) k2)
  exact le_sup (f:=F A c k) r2

#print axioms valerian_collect

end FiveSeedForest
