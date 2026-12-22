import TulipBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tulip_block (H : Sweetpea e d j h u g m q)
    (T : Tamarisk d j u q w A n X v L Y) (S : TulipScale u g m p n v l a b c r)
    (size : A≤2^p) (large : 1<A) (short : 2*p<3*l) :
    ∃ B, d=A+2^(3*l)*B ∧ 2∣B ∧ Ivy B := by
  have ns := S.ns
  have ps := S.ps
  have bp := S.bp
  have ap := S.ap
  let B := 2^b*X
  have eq : d=A+2^(3*l)*B := by
    unfold B
    rw [←mul_assoc,←pow_add,←ns,T.split]
  have ev : 2∣B := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : b≠0)) _
  have lt : A-1<2^(3*l) := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show p≤3*l by omega)
    omega
  have hit : (d-1)/2^(3*l)=B := by
    rw [show d-1=A-1+2^(3*l)*B by omega,
      Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt lt,zero_add]
  exact ⟨B,eq,ev,by rw [←hit];apply ixora_zero H.legal;rw [hit];omega⟩

#print axioms tulip_block

end FiveSeedForest
