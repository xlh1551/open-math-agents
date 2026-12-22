import JonquilGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kna_shift (op : Odd p) (orr : Odd r) (fac : e=p*r)
    (shift : r+2*k=A*(p-1)+1) :
    e/2+k=(p/2)*(r+A) := by
  have hp := Nat.odd_iff.mp op
  have pr : p-1=p/2*2 := by omega
  have eq : r+2*k=2*(p/2*A)+1 := by rw [shift,pr];ring
  rw [kalmia_half op orr fac,mul_add]
  omega

def knaIndex (A p : ℕ) : ℕ :=
  if A%2=1 then 3 else
  if p%8=1 then 7 else
  if p%8=3 then 3 else
  if p%8=5 then 4 else 0

structure KnautiaData (e p k b c : ℕ) (R : ℤ) : Prop where
  base : 2^Nat.log 2 e<4*p^2
  odd : Odd (c*p)
  dv : c*p∣120*e
  weight : 2^b≤c^2
  sign : R=1 ∨ R= -1
  hit : (2:ℤ)^(e/2+k) ≡ R [ZMOD ↑(c*p)]

theorem kna_data {R : ℤ} (base : 2^Nat.log 2 e<4*p^2) (op : Odd p)
    (dp : p∣e) (res : (2:ℤ)^((e+2*k)/2) ≡ R [ZMOD ↑(c*p)])
    (sign : R=1 ∨ R= -1) (facts : Odd c ∧ c∣120 ∧ 2^b≤c^2) :
    KnautiaData e p k b c R :=
  ⟨base,facts.1.mul op,mul_dvd_mul facts.2.1 dp,facts.2.2,sign,by
    rw [show e/2+k=(e+2*k)/2 by omega]
    exact res⟩

#print axioms kna_shift
#print axioms kna_data

end FiveSeedForest
