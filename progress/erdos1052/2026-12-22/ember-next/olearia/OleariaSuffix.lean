import OleariaSearch

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 24000000

theorem ole_clear_73441 : nemClear 73441=true := by decide +kernel
theorem ole_clear_143648 : nemClear 143648=true := by decide +kernel
theorem ole_clear_152881 : nemClear 152881=true := by decide +kernel
theorem ole_clear_203401 : nemClear 203401=true := by decide +kernel
theorem ole_clear_231361 : nemClear 231361=true := by decide +kernel
theorem ole_clear_246016 : nemClear 246016=true := by decide +kernel
theorem ole_clear_287296 : nemClear 287296=true := by decide +kernel
theorem ole_clear_301088 : nemClear 301088=true := by decide +kernel
theorem ole_clear_401408 : nemClear 401408=true := by decide +kernel
theorem ole_clear_492032 : nemClear 492032=true := by decide +kernel
theorem ole_clear_516128 : nemClear 516128=true := by decide +kernel
theorem ole_clear_602176 : nemClear 602176=true := by decide +kernel
theorem ole_clear_802816 : nemClear 802816=true := by decide +kernel
theorem ole_clear_1032256 : nemClear 1032256=true := by decide +kernel
theorem ole_clear_1048600 : nemClear 1048600=true := by decide +kernel
theorem ole_clear_1175056 : nemClear 1175056=true := by decide +kernel
theorem ole_clear_1223255 : nemClear 1223255=true := by decide +kernel
theorem ole_clear_2298368 : nemClear 2298368=true := by decide +kernel
theorem ole_clear_2350112 : nemClear 2350112=true := by decide +kernel
theorem ole_clear_2446096 : nemClear 2446096=true := by decide +kernel
theorem ole_clear_3254416 : nemClear 3254416=true := by decide +kernel
theorem ole_clear_3701776 : nemClear 3701776=true := by decide +kernel
theorem ole_clear_3936256 : nemClear 3936256=true := by decide +kernel
theorem ole_clear_4177936 : nemClear 4177936=true := by decide +kernel
theorem ole_clear_4817408 : nemClear 4817408=true := by decide +kernel
theorem ole_clear_4892192 : nemClear 4892192=true := by decide +kernel
theorem ole_clear_6422528 : nemClear 6422528=true := by decide +kernel
theorem ole_clear_6508832 : nemClear 6508832=true := by decide +kernel
theorem ole_clear_7403552 : nemClear 7403552=true := by decide +kernel
theorem ole_clear_7872512 : nemClear 7872512=true := by decide +kernel
theorem ole_clear_7900313 : nemClear 7900313=true := by decide +kernel
theorem ole_clear_8258048 : nemClear 8258048=true := by decide +kernel
theorem ole_clear_8355872 : nemClear 8355872=true := by decide +kernel
theorem ole_clear_8384513 : nemClear 8384513=true := by decide +kernel

theorem ole_clear (ok : oleList N=true) : nemClear N=true := by
  simp [oleList] at ok
  rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl
  · exact ole_clear_73441
  · exact ole_clear_143648
  · exact ole_clear_152881
  · exact ole_clear_203401
  · exact ole_clear_231361
  · exact ole_clear_246016
  · exact ole_clear_287296
  · exact ole_clear_301088
  · exact ole_clear_401408
  · exact ole_clear_492032
  · exact ole_clear_516128
  · exact ole_clear_602176
  · exact ole_clear_802816
  · exact ole_clear_1032256
  · exact ole_clear_1048600
  · exact ole_clear_1175056
  · exact ole_clear_1223255
  · exact ole_clear_2298368
  · exact ole_clear_2350112
  · exact ole_clear_2446096
  · exact ole_clear_3254416
  · exact ole_clear_3701776
  · exact ole_clear_3936256
  · exact ole_clear_4177936
  · exact ole_clear_4817408
  · exact ole_clear_4892192
  · exact ole_clear_6422528
  · exact ole_clear_6508832
  · exact ole_clear_7403552
  · exact ole_clear_7872512
  · exact ole_clear_7900313
  · exact ole_clear_8258048
  · exact ole_clear_8355872
  · exact ole_clear_8384513

#print axioms ole_clear_73441
#print axioms ole_clear_143648
#print axioms ole_clear_152881
#print axioms ole_clear_203401
#print axioms ole_clear_231361
#print axioms ole_clear_246016
#print axioms ole_clear_287296
#print axioms ole_clear_301088
#print axioms ole_clear_401408
#print axioms ole_clear_492032
#print axioms ole_clear_516128
#print axioms ole_clear_602176
#print axioms ole_clear_802816
#print axioms ole_clear_1032256
#print axioms ole_clear_1048600
#print axioms ole_clear_1175056
#print axioms ole_clear_1223255
#print axioms ole_clear_2298368
#print axioms ole_clear_2350112
#print axioms ole_clear_2446096
#print axioms ole_clear_3254416
#print axioms ole_clear_3701776
#print axioms ole_clear_3936256
#print axioms ole_clear_4177936
#print axioms ole_clear_4817408
#print axioms ole_clear_4892192
#print axioms ole_clear_6422528
#print axioms ole_clear_6508832
#print axioms ole_clear_7403552
#print axioms ole_clear_7872512
#print axioms ole_clear_7900313
#print axioms ole_clear_8258048
#print axioms ole_clear_8355872
#print axioms ole_clear_8384513
#print axioms ole_clear

end FiveSeedForest
