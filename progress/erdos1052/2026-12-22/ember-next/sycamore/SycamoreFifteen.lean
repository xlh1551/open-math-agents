import SweetpeaWidth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sycamore_fifteen (legal : Ivy z) (md : z ≡ x [MOD 2^n])
    (small : 2*x<2^n) : 15∣x := by
  cases n with
  | zero => rw [pow_zero] at small;omega
  | succ i =>
    rw [pow_succ] at small md
    let v := z/(2^i*2)
    have eq : z=x+2^i*(2*v) := by
      have rem : z%(2^i*2)=x := Eq.trans md (Nat.mod_eq_of_lt (by omega))
      have := Nat.mod_add_div z (2^i*2)
      rw [rem,mul_assoc] at this
      exact this.symm
    have ok : Ivy v := by
      apply lantana_cut legal (i:=i)
      rw [eq,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (by omega),zero_add]
    have dv := Nat.dvd_of_mod_eq_zero (nerine_fifteen legal)
    rw [eq] at dv
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (Nat.dvd_of_mod_eq_zero (nerine_fifteen ok)) 2) (2^i))).mpr dv

theorem sycamore_separator (legal : Ivy (d-1)) (dp : 0<d) (ap : 0<A) (sm : 2*(A-1)<2^w)
    (md : d ≡ A [MOD 2^w]) : A%15=1 := by
  have val : d-1 ≡ A-1 [MOD 2^w] := by
    apply Nat.ModEq.add_right_cancel' 1
    rwa [Nat.sub_add_cancel dp,Nat.sub_add_cancel ap]
  have := sycamore_fifteen legal val sm
  omega

#print axioms sycamore_fifteen
#print axioms sycamore_separator

end FiveSeedForest
