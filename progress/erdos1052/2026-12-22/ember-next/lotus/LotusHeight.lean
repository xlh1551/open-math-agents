import LotusExample

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem lotus_bits : Nat.log 2 lotusE=511 := by
  have upper := (Nat.log_lt_iff_lt_pow (by decide : 1<2)
    (by decide +kernel : lotusE≠0)).mpr (by decide +kernel : lotusE<2^512)
  have lower := Nat.le_log_of_pow_le (by decide : 1<2) (by decide +kernel : 2^511≤lotusE)
  omega

theorem lotus_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (form : padicValNat 2 n=lotusE) : 4*bayHeight d+1029≤padicValNat 2 n := by
  have div : 16*kerriaQ 256∣padicValNat 2 n-1 := by
    rw [form,lotus_product]
    decide +kernel
  exact lotus_saving D free div (by rw [form];decide +kernel)

theorem lotus_double {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (form : padicValNat 2 n=lotusE) :
    (padicValNat 2 n).Prime ∧ padicValNat 2 n%6=1 ∧
    4*bayHeight d+2*Nat.log 2 (padicValNat 2 n)+7≤padicValNat 2 n := by
  have ht := lotus_height D free form
  rw [form] at ht ⊢
  rw [lotus_bits]
  exact ⟨lotus_cert,by decide +kernel,ht⟩

#print axioms lotus_bits
#print axioms lotus_height
#print axioms lotus_double

end FiveSeedForest
