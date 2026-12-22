import WisteriaScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem wisteria_shrink (le : h≤w) (pd : p∣R)
    (unit : ¬(p:ℤ)∣δ) (bound : δ.natAbs≤U*2^h)
    (md : (R:ℤ)*(((d-1)/2^i:ℕ):ℤ) ≡ δ [ZMOD (2:ℤ)^w]) :
    ∃ y : ℤ, ¬(p:ℤ)∣y ∧ y.natAbs≤U+R ∧
      (R:ℤ)*(((d-1)/2^(i+h):ℕ):ℤ) ≡ y [ZMOD (2:ℤ)^(w-h)] := by
  let Y := (d-1)/2^i
  have zp : 0<(2:ℕ)^h := by positivity
  have eq := Nat.mod_add_div Y (2^h)
  rw [pow_add 2 i h,←Nat.div_div_eq_div_mul]
  apply ulmus_carry zp eq.symm (Nat.mod_lt Y zp).le pd unit bound
  push_cast
  rw [←pow_add,Nat.add_sub_of_le le]
  exact md

#print axioms wisteria_shrink

end FiveSeedForest
