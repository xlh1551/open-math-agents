import XanthiumArithmetic

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem xanthium_above (bad : PoppyBad e d) (ep : e.Prime)
    (narrow : e≤2*bayWidth d+Nat.log 2 e+b) (cm : c≤B) (lt : c<e) (dv : 2^a∣e-c) :
    a<2^((5*(b+B)+455)/18+1) := by
  by_cases zero : a=0
  · rw [zero];positivity
  have le := Nat.le_of_dvd (by omega : 0<e-c) dv
  have sa := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^a≤e by omega)
  have dist : Nat.log 2 e+3≤e-2*bayWidth d := by
    obtain ⟨n,S,D,free,rfl,fail⟩ := bad
    obtain ⟨_,_,_,H⟩ := ginger_data D free ep fail
    exact H.dist
  let w := (a+1)/2
  have md : c ≡ e [MOD 2^w] := (Nat.modEq_iff_dvd' lt.le).mpr
    ((pow_dvd_pow 2 (by unfold w;omega : w≤a)).trans dv)
  have rem : e%2^w≤2^B := by
    unfold Nat.ModEq at md
    rw [←md]
    exact (Nat.mod_le _ _).trans (cm.trans (Nat.lt_two_pow_self (n:=B)).le)
  have step := quinoa_gain (t:=a) bad ep (by omega) (by unfold w;omega)
    (by unfold w;omega) rem
  exact (Nat.log_lt_iff_lt_pow (by decide : 1<2) zero).mp (by omega)

#print axioms xanthium_above

end FiveSeedForest
