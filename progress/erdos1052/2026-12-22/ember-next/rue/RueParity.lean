import RueDigits

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem rue_odd (hit : Q*d ≡ 1 [MOD 2^w]) (small : l<w)
    (oq : Odd Q) (dp : 0<d) (eq : Q*F+1=2^l) :
    ∃ P : ℕ, d-1+F+1=2^l*P ∧ P%2=1 := by
  have aux := (hit.of_dvd (pow_dvd_pow 2 (show l+1≤w by omega))).add_right (Q*F)
  rw [←mul_add,add_comm 1,eq,pow_succ] at aux
  have dv := Nat.modEq_zero_iff_dvd.mp ((aux.of_dvd (dvd_mul_right _ _)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  obtain ⟨P,link⟩ := ((Nat.coprime_two_right.mpr oq).pow_right l).symm.dvd_of_dvd_mul_left dv
  refine ⟨P,by omega,?_⟩
  rw [link,mul_left_comm] at aux
  have md : Q*P ≡ 1 [MOD 2] := Nat.ModEq.mul_left_cancel' (by positivity : 2^l≠0)
    (by rw [mul_one];exact aux)
  unfold Nat.ModEq at md
  rw [Nat.mul_mod,Nat.odd_iff.mp oq] at md
  omega

theorem rue_one (legal : Ivy z) (eq : z+F+1=2^(r+T)*P) (odd : P%2=1)
    (lo : 2^T<F) (hi : 16384*F<16384*2^T+F)
    (rp : 1≤r) (par : r%2=0) : False := by
  rw [pow_add,mul_right_comm] at eq
  have val := rue_complement (N:=1) (by positivity) eq (by omega) (by omega)
  rw [show 2^r*P=2^(r-1+1)*(2*(P/2)+1) by rw [Nat.sub_add_cancel rp,show 2*(P/2)+1=P by omega]] at val
  have := lantana_run legal val
  omega

#print axioms rue_odd
#print axioms rue_one

end FiveSeedForest
