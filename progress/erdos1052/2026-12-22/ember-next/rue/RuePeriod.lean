import RueRatio

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem rue_period (legal : Ivy (d-1)) (dp : 0<d) (hit : Q*d ≡ 1 [MOD 2^w])
    (oq : Odd Q) (base : Q+E=c*2^r) (ep : 3≤E) (cap : 16384*E≤2^r)
    (rp : 1≤r) (cp : 1≤c) (small : c≤15) (par : c%2=1) (one : c=1 → r%2=0) :
    ∀ l : ℕ, 0<l → l<w → ¬Q∣2^l-1 := by
  intro l lp lw dv
  obtain ⟨F,eq⟩ := dv
  have big := one_lt_pow₀ (by decide : (1:ℕ)<2) lp.ne'
  have link : Q*F+1=2^l := by omega
  have fp : 0<F := by by_contra! h;rw [show F=0 by omega,mul_zero] at link;omega
  have rl : r≤l := by
    have high : 2^r≤c*2^r := Nat.le_mul_of_pos_left _ cp
    have : Q≤Q*F := Nat.le_mul_of_pos_right _ fp
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) (show l+1≤r by omega)
    rw [pow_succ] at this
    omega
  obtain ⟨T,rfl⟩ := Nat.exists_eq_add_of_le rl
  obtain ⟨P,dec,odd⟩ := rue_odd hit lw oq dp link
  obtain ⟨large,lo,hi⟩ := rue_ratio base cp ep cap fp link
  by_cases x : c=1
  · have pr := one x
    rw [x,one_mul] at lo hi
    exact rue_one legal dec odd lo hi rp pr
  exact rue_digits legal dec large lo hi (by omega) small par

#print axioms rue_period

end FiveSeedForest
