import SedgeIndex

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sedge_powers_shift (fac : e=p*v) (odd : Odd e) (ou : u%2=1) (len : p=2*n+1) :
    (2^((v+u)/2))^2=2^u*2^v ∧
    2^((e+u)/2)=2^((v+u)/2)*(2^v)^n ∧
    (2^((e+u)/2))^2=2^u*2^e := by
  have := Nat.odd_iff.mp odd
  have t : e=2*(v*n)+v := by rw [fac,len];ring
  refine ⟨?_,?_,?_⟩
  · rw [←pow_mul,←pow_add,show (v+u)/2*2=u+v by omega]
  · rw [←pow_mul,←pow_add,show (e+u)/2=(v+u)/2+v*n by omega]
  rw [←pow_mul,←pow_add,show (e+u)/2*2=u+e by omega]

theorem sedge_divisor {P : ℕ} (fac : e=p*v) (odd : Odd p)
    (eq : P*d*(H+Y)=H^2+B) (sq : H^2=B*2^e) (cop : Nat.Coprime (2^v+1) (P*d))
    (sum : 2*Y=x+q) (shift : H=R*T^n) :
    ((2^v+1:ℕ):ℤ)∣(x:ℤ)+q+2*R*(T:ℤ)^n := by
  have seed : 2^v+1∣2^e+1 := by
    rw [fac,mul_comm,pow_mul]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^v) 1
  have dv : 2^v+1∣H+Y := by
    apply cop.dvd_of_dvd_mul_left
    rw [eq,sq,←mul_add_one]
    exact dvd_mul_of_dvd_right seed _
  have twice := dvd_mul_of_dvd_right dv 2
  rw [mul_add,sum,shift,←mul_assoc,add_comm (2*R*T^n)] at twice
  exact_mod_cast twice

#print axioms sedge_powers_shift
#print axioms sedge_divisor

end FiveSeedForest
