import IrisTerminal

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem iris_expansion (S : IrisTerminal u q m a b t) :
    q*(t*a^2)+2*2^m*t=1+(2^(2*m)*t^2+2^(u-2*m)*a^4) := by
  have h := congrArg (fun v : ℕ => v^2) S.link
  have k := congrArg (fun v : ℕ => v*a^2) S.norm
  rw [show 2^(2*m)=(2^m)^2 by rw [mul_comm 2 m,pow_mul]]
  nlinarith only [h,k,S.link]

theorem iris_obstruction (S : IrisTerminal u q m a b t)
    (legal : Ivy (d-1)) (dp : 0<d) (oq : Odd q)
    (inv : q*d ≡ 1 [MOD 2^u]) (large : 3≤m) (far : 3*m+3≤u) :
    2^m<t*a^2 := by
  have base : q*(t*a^2)+2*2^m*t ≡ 1 [MOD 2^(m+3)] := by
    rw [iris_expansion S]
    exact Nat.add_modEq_left_iff.mpr (dvd_add
      (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : m+3≤2*m)) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : m+3≤u-2*m)) _))
  have small : q*(t*a^2) ≡ 1 [MOD 4] := by
    apply Nat.ModEq.trans _ (base.of_dvd (show 4∣2^(m+3) from pow_dvd_pow 2 (by omega : 2≤m+3)))
    exact (Nat.add_modEq_left_iff.mpr
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : 2≤m)) 2) t)).symm
  have rep := (iris_mod_four small).mul_left' (2*2^m)
  rw [show 2*2^m*4=2^(m+3) by rw [pow_add];ring] at rep
  have hit : q*(t*a^2+2*2^m) ≡ 1 [MOD 2^(m+3)] := by
    rw [mul_add,mul_comm q (2*2^m)]
    exact (rep.add_left _).trans base
  have ap := S.ap
  have tp := S.tp
  apply iris_block legal dp (by positivity : 0<t*a^2)
  exact Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr oq).pow_right (m+3)).symm
    ((inv.of_dvd (pow_dvd_pow 2 (by omega : m+3≤u))).trans hit.symm)

#print axioms iris_expansion
#print axioms iris_obstruction

end FiveSeedForest
