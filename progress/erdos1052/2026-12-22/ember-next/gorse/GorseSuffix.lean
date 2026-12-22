import GorsePrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def gorseDigits (p v : ℕ) := ∑ i ∈ range v, 2^(p*i)

theorem gorse_digits (p v : ℕ) :
    (2^p-1)*gorseDigits p v+1=2^(p*v) := by
  have pos : 0<2^p := by positivity
  induction v with
  | zero => simp [gorseDigits]
  | succ v ih =>
    have step : gorseDigits p (v+1)=gorseDigits p v+2^(p*v) := by
      unfold gorseDigits
      rw [sum_range_succ]
    rw [step,mul_add,add_right_comm,ih,mul_add p v 1,mul_one,pow_add]
    rw [←one_add_mul,show 1+(2^p-1)=2^p by omega,mul_comm]

theorem gorse_suffix (top : w≤b+p*v)
    (res : e ≡ x+2^b*y*gorseDigits p v [MOD 2^w])
    (eq : c+2^b*y=(2^p-1)*x) : (2^p-1)*e ≡ c [MOD 2^w] := by
  apply (res.mul_left (2^p-1)).trans
  have val : (2^p-1)*(x+2^b*y*gorseDigits p v)=2^(b+p*v)*y+c := by
    rw [pow_add,mul_add,←eq,←gorse_digits]
    ring
  rw [val]
  exact Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 top) _)

theorem gorse_periodic (bad : PoppyBad e d) (ep : e.Prime) (pp : 0<p)
    (top : (Nat.log 2 e+1)/2≤b+p*v)
    (res : e ≡ x+2^b*y*gorseDigits p v [MOD 2^((Nat.log 2 e+1)/2)])
    (eq : c+2^b*y=(2^p-1)*x) (high : 5*(2^p-1)≤6*c) (low : c≤2^L) :
    let s := Nat.log 2 e
    5*s+18*Nat.log 2 s≤5*(e-2*bayWidth d+L)+455 := by
  have ev := dvd_pow_self 2 pp.ne'
  have pos : 0<2^p := by positivity
  exact gorse_prime bad ep (by omega : (2^p-1)%2=1) high (gorse_suffix top res eq) low

#print axioms gorse_digits
#print axioms gorse_suffix
#print axioms gorse_periodic

end FiveSeedForest
