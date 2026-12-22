import TamariskFifteen

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tamarisk_phase (H : Sweetpea e d j h u g m q)
    (T : Tamarisk d j u q w A n X v L Y) : j%4=1 := by
  have eq := tamarisk_fifteen H T
  change (2^j-d)^2%15=1 at eq
  rw [Nat.pow_mod] at eq
  have dm : d%15=1 := by have := nerine_fifteen H.legal;have := H.lower.big;omega
  have top := H.lower.below
  have red := nerine_cycle j
  have := Nat.mod_lt j (by decide : 0<4)
  interval_cases j%4 <;> norm_num at red ⊢
  · rw [show (2^j-d)%15=0 by omega] at eq;norm_num at eq
  · rw [show (2^j-d)%15=3 by omega] at eq;norm_num at eq
  · rw [show (2^j-d)%15=7 by omega] at eq;norm_num at eq

theorem tamarisk_width (bad : PoppyBad e d) (side : 2*bayWidth d≤e)
    (ap : 0<A) (size : A≤2^p) (res : d ≡ A [MOD 2^w] ∨ 2^w∣d+A) :
    let j := bayWidth d
    let u := e-2*j
    let g := e+4-4*bayHeight d
    u<2*w → w≤u → u<4*p+g ∨ j%4=1 := by
  intro j u g lo hi
  obtain ⟨m,q,H⟩ := sweetpea_data bad side
  rcases res with md|dv
  · by_cases cap : 4*p+g≤u
    · obtain ⟨_,_,_,_,_,T⟩ := tamarisk_label H cap lo hi ap size md
      exact Or.inr (tamarisk_phase H T)
    exact Or.inl (lt_of_not_ge cap)
  exact Or.inl (sweetpea_bound H lo hi dv size).1

#print axioms tamarisk_phase
#print axioms tamarisk_width

end FiveSeedForest
