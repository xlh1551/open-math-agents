import AcrocliniumOne
import AcrocliniumUpper

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem acr_nonzero (_op : Odd p) (om : Odd m) (ml : 3≤m) (tt : t=2*k+1)
    (dd : D=2^k) (ou : u%2=1) (hh : H=2^((u+1)/2)) (alt : C=1 ∨ C=2^u)
    (large : C=2^u → 4*2^u≤q) (eq8 : q ≡ 1+2^u [MOD 8])
    (eq : q+2*H*D+2*p*b=1+2^u+2*C*D^2+2*p*a)
    (mag : 2*a≤m*H ∧ 2*b≤H) :
    sldForm m D (m*C:ℕ) (m*H:ℕ) (acrL m t D C H a b)≠0 := by
  have bb : 2≤2^u := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1≤u by omega)
  have hb : H≤2^u := by rw [hh];exact Nat.pow_le_pow_right (by decide) (by omega)
  by_cases hk : k=0
  · have even : 2∣H := by rw [hh];exact pow_dvd_pow 2 (show 1≤(u+1)/2 by omega)
    have td : t=1 := by omega
    have one : D=1 := by rw [dd,hk,pow_zero]
    rw [one] at eq
    rw [td,one]
    rcases alt with rfl|rfl
    · exact acr_one_low om ml even eq8 eq
    exact acr_one_high om ml hb bb (large rfl) eq
  have dp : 2≤D := by
    rw [dd]
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1≤k by omega)
  rcases alt with rfl|rfl
  · have even : 2∣D := by rw [dd];exact pow_dvd_pow 2 (show 1≤k by omega)
    rw [Nat.mul_one]
    exact sld_lower om even _ _
  exact acr_upper_large om ml (acr_t tt dd) dp (by omega) hb mag

#print axioms acr_nonzero

end FiveSeedForest
