import EchinaceaSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W C : ℤ} {f : ℕ → ℤ}

def ehRoot (s r : ℕ) := Nat.sqrt ((abSlots s+2)*r)

theorem eh_count (bad : PoppyBad e d) (len : L=bayWidth d-bayHeight d)
    (pos : 1≤W) (odd : W%2=1) (bound : |W|≤2^p) (start : |C|≤2^p)
    (coeff : ∀ i<L, |f i|≤2^p)
    (dvd : (2:ℤ)^L∣W*((2^bayWidth d-d:ℕ):ℤ)-xerPartial C f L)
    (size : R=yaSpan e d p) (big : 524599≤e) (wide : 4*e≤17*L)
    (cap : 9*R^2<16*e*(2^u*g)) :
    Nat.log 2 e≤13+u+Nat.log 2 g+4*ehRoot (Nat.log 2 e) (xerSupport L f).card := by
  let s := Nat.log 2 e
  let r := (xerSupport L f).card
  let M := (abSlots s+2)*r
  let A := Nat.sqrt M
  change s≤13+u+Nat.log 2 g+4*A
  have sl : 19≤s := Nat.le_log_of_pow_le (by decide) (by omega)
  have hi : M<(A+1)^2 := by simpa only [sq,Nat.succ_eq_add_one] using Nat.lt_succ_sqrt M
  by_contra! no
  have small : L<14*R*4^A := by
    by_contra! room
    have le := Nat.mul_le_mul_left (14*R) (show 1≤4^A from Nat.one_le_pow _ _ (by decide))
    rw [mul_one] at le
    have many : 1≤r := eh_many bad len size pos odd bound start coeff dvd (le.trans room)
    have ap : 0<A := by
      have minM : 1≤M := Nat.mul_le_mul (by omega : 1≤abSlots s+2) many
      by_contra! empty
      rw [show A=0 by omega] at hi
      norm_num at hi
      omega
    have fit := ab_slots rfl sl (by omega : 11+4*A<s) (by omega : A-1+1=A)
    have stop : 56*R*4^(A-1)≤L := by
      have eq : 4^A=4^(A-1)*4 := by rw [←pow_succ,show A-1+1=A by omega]
      rw [eq] at room
      nlinarith only [room]
    have step := dt_both bad len pos odd bound start coeff dvd size stop (.inl fit)
    rw [show A-1+2=A+1 by omega] at step
    exact (not_lt_of_ge step) hi
  have z : s≤13+Nat.log 2 (2^u*g)+4*A := ab_log big wide cap small
    (by decide : 17^2*14^2<9*2^13)
  have := eh_log g u
  omega

#print axioms eh_count

end FiveSeedForest
