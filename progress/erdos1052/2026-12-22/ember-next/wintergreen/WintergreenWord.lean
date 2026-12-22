import WintergreenScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem winter_word (H : DaffodilData j u (j-h+1) f (2^j-d) R q B k)
    (high : 1≤h) (hj : h≤j) (legal : Ivy (d-1)) (lo : 2^(j-h)≤2^j-d) :
    Ivy (R-1) ∧ ∃W : ℕ,d-1=R-1+2^(j-h+1)*W := by
  have odd := H.odd
  have eq := H.comp
  have sm : 2*(R-1)<2^(j-h+1) := by rw [pow_succ] at eq ⊢;omega
  obtain ⟨X,pw⟩ := pow_dvd_pow 2 (by omega : j-h+1≤j)
  have pos : 0<X := by
    by_contra! no
    rw [show X=0 by omega,mul_zero] at pw
    exact (by positivity : 0<2^j).ne pw.symm
  have large : 0<2^(j-h) := by positivity
  have up := Nat.pow_le_pow_right (by decide : 0<2) (show j-h+1≤j by omega)
  have hit : d-1=R-1+2^(j-h+1)*(X-1) := by
    rw [Nat.mul_sub,mul_one,←pw];omega
  exact ⟨verbena_word legal hit sm,X-1,hit⟩

#print axioms winter_word

end FiveSeedForest
