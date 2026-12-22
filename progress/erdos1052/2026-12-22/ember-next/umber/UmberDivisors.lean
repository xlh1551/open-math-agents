import UmberSplit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem umber_divisors (pos : 0<y) (cap : y≤(2^b)^(j+1)) :
    (umberDiv y b).card≤2^j := by
  induction j generalizing y with
  | zero =>
    rw [pow_one] at cap
    exact umber_unit pos (fun p _ dv => (Nat.le_of_dvd pos dv).trans cap)
  | succ j ih =>
    by_cases no : ∀p : ℕ, p.Prime → p∣y → p≤2^b
    · exact (umber_unit pos no).trans (show 0<2^(j+1) by positivity)
    push Not at no
    obtain ⟨p,hp,⟨r,fac⟩,high⟩ := no
    have rp : 0<r := by
      by_contra! z
      rw [fac,show r=0 by omega,mul_zero] at pos
      omega
    have rc : r≤(2^b)^(j+1) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0<2^b by positivity)
      rw [pow_succ' _ (j+1)] at cap
      exact (Nat.mul_le_mul_right _ high.le).trans (fac.ge.trans cap)
    rw [pow_succ' 2]
    exact (umber_split hp pos fac b).trans (Nat.mul_le_mul_left _ (ih rp rc))

#print axioms umber_divisors

end FiveSeedForest
