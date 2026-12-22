import SalviaBorrow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W ε : ℕ}

theorem salvia_avoid (legal : Ivy z) (small : ε≤1)
    (md : W+z/2^j+ε ≡ z/2^i [MOD 2^(v+12)]) : W/2^v%4096≠2634 := by
  intro hit
  obtain ⟨b,bb,h⟩ := salvia_borrow small md
  have x := salvia_word legal (i+v)
  have y := salvia_word legal (j+v)
  rw [pow_add,←Nat.div_div_eq_div_mul] at x y
  obtain ⟨_,no,alsoNo⟩ := x
  obtain ⟨yes,_⟩ := y
  rw [Nat.ModEq,Nat.add_mod,Nat.add_mod (W/2^v),hit] at h
  rcases show b=0 ∨ b=1 by omega with rfl|rfl
  · have eq : (z/2^i/2^v%4096+1462)%4096=z/2^j/2^v%4096 := by omega
    rw [eq,yes] at no
    contradiction
  · have eq : (z/2^i/2^v%4096+1461)%4096=z/2^j/2^v%4096 := by omega
    rw [eq,yes] at alsoNo
    contradiction

#print axioms salvia_avoid

end FiveSeedForest
