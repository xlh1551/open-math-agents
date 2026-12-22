import LotusPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def lotusE : ℕ := 11035519005537721405088135173378342259016329286471182754663473821775786179525114469611464753618927367333591387058327678055458548030364317840671039320752129

theorem lotus_product : kerriaQ 256=5315301274689538390141005286810134870531454394247194499 := by decide +kernel

theorem lotus_form : lotusE=243*kerriaQ 256*2^322+1 := by
  rw [lotus_product]
  decide +kernel

theorem lotus_test : lotusPow 13 lotusE 511 ((lotusE-1)/2)=lotusE-1 := by
  decide +kernel

theorem lotus_cert : lotusE.Prime := by
  have hit := lotus_pow 13 lotusE (by decide +kernel : (lotusE-1)/2<2^511)
  rw [lotus_test] at hit
  have shape : (lotusE-1)/2=1291618209749557828804264284694862773539143417802068263257*2^321 := by decide +kernel
  rw [shape] at hit
  exact lotus_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) hit.symm

#print axioms lotus_product
#print axioms lotus_form
#print axioms lotus_test
#print axioms lotus_cert

end FiveSeedForest
