import QuercusLog

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P X α β : ℤ} {S : ℕ → Finset ℕ}

theorem quercus_product (lp : 0<l) (ap : 5≤a)
    (low : l≤(quillSamples (a-2)).card) (high : m≤2*(a-2)+2+Nat.log 2 l)
    (size : s≤l*(34*a+2*(quillSamples m).card)) (sp : 0<s) :
    324*Nat.log 2 s≤16888+295*a := by
  let n := 2*(a-2)+2+Nat.log 2 l
  have first := (Nat.mul_le_mul_left (33^(a-2)) low).trans (quill_samples _)
  have len := quercus_weight (B:=414) first lp (by decide +kernel)
  have second := quercus_sum (n:=n) high (show a≤n by unfold n;omega)
  have together := Nat.mul_le_mul first second
  rw [mul_mul_mul_comm,mul_mul_mul_comm (2^23),←pow_add,←pow_add] at together
  have charge := (Nat.mul_le_mul_left (33^(a-2+n)) size).trans together
  have both := quercus_weight (B:=846) charge sp (by decide +kernel)
  unfold n at both
  omega

theorem quercus_quill (ap : 5≤a) (rate : Quercus quillSamples a s) (sp : 0<s) :
    324*Nat.log 2 s≤16888+295*a := by
  obtain ⟨l,m,lp,low,high,size⟩ := rate
  exact quercus_product lp ap low high size sp

#print axioms quercus_product
#print axioms quercus_quill

end FiveSeedForest
