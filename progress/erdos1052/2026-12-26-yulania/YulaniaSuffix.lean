import YulaniaRows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 36000000

theorem yul_clear_16777240 : nemClear 16777240=true := by decide +kernel
theorem yul_clear_16900321 : nemClear 16900321=true := by decide +kernel
theorem yul_clear_18412681 : nemClear 18412681=true := by decide +kernel
theorem yul_clear_18800896 : nemClear 18800896=true := by decide +kernel
theorem yul_clear_38576521 : nemClear 38576521=true := by decide +kernel
theorem yul_clear_38950081 : nemClear 38950081=true := by decide +kernel
theorem yul_clear_39137536 : nemClear 39137536=true := by decide +kernel
theorem yul_clear_39144160 : nemClear 39144160=true := by decide +kernel
theorem yul_clear_51423241 : nemClear 51423241=true := by decide +kernel
theorem yul_clear_51854401 : nemClear 51854401=true := by decide +kernel
theorem yul_clear_52070656 : nemClear 52070656=true := by decide +kernel
theorem yul_clear_58997761 : nemClear 58997761=true := by decide +kernel
theorem yul_clear_59228416 : nemClear 59228416=true := by decide +kernel
theorem yul_clear_63218401 : nemClear 63218401=true := by decide +kernel
theorem yul_clear_65141041 : nemClear 65141041=true := by decide +kernel
theorem yul_clear_66113161 : nemClear 66113161=true := by decide +kernel
theorem yul_clear_66601921 : nemClear 66601921=true := by decide +kernel
theorem yul_clear_66846976 : nemClear 66846976=true := by decide +kernel
theorem yul_clear_33751328 : nemClear 33751328=true := by decide +kernel
theorem yul_clear_35751968 : nemClear 35751968=true := by decide +kernel
theorem yul_clear_36773888 : nemClear 36773888=true := by decide +kernel
theorem yul_clear_37601792 : nemClear 37601792=true := by decide +kernel
theorem yul_clear_75595808 : nemClear 75595808=true := by decide +kernel
theorem yul_clear_77078528 : nemClear 77078528=true := by decide +kernel
theorem yul_clear_78275072 : nemClear 78275072=true := by decide +kernel
theorem yul_clear_102760448 : nemClear 102760448=true := by decide +kernel
theorem yul_clear_104141312 : nemClear 104141312=true := by decide +kernel
theorem yul_clear_104487968 : nemClear 104487968=true := by decide +kernel
theorem yul_clear_118456832 : nemClear 118456832=true := by decide +kernel
theorem yul_clear_118826528 : nemClear 118826528=true := by decide +kernel
theorem yul_clear_125960192 : nemClear 125960192=true := by decide +kernel
theorem yul_clear_126341408 : nemClear 126341408=true := by decide +kernel
theorem yul_clear_130185248 : nemClear 130185248=true := by decide +kernel
theorem yul_clear_132128768 : nemClear 132128768=true := by decide +kernel
theorem yul_clear_133693952 : nemClear 133693952=true := by decide +kernel
theorem yul_clear_134086688 : nemClear 134086688=true := by decide +kernel
theorem yul_clear_67502656 : nemClear 67502656=true := by decide +kernel
theorem yul_clear_71503936 : nemClear 71503936=true := by decide +kernel
theorem yul_clear_71571601 : nemClear 71571601=true := by decide +kernel
theorem yul_clear_73547776 : nemClear 73547776=true := by decide +kernel
theorem yul_clear_151191616 : nemClear 151191616=true := by decide +kernel
theorem yul_clear_154157056 : nemClear 154157056=true := by decide +kernel
theorem yul_clear_205520896 : nemClear 205520896=true := by decide +kernel
theorem yul_clear_208975936 : nemClear 208975936=true := by decide +kernel
theorem yul_clear_237653056 : nemClear 237653056=true := by decide +kernel
theorem yul_clear_252682816 : nemClear 252682816=true := by decide +kernel
theorem yul_clear_260370496 : nemClear 260370496=true := by decide +kernel
theorem yul_clear_264257536 : nemClear 264257536=true := by decide +kernel
theorem yul_clear_268173376 : nemClear 268173376=true := by decide +kernel
theorem yul_clear_268304401 : nemClear 268304401=true := by decide +kernel
theorem yul_clear_268402696 : nemClear 268402696=true := by decide +kernel

theorem yul_clear (ok : yulList N=true) : nemClear N=true := by
  simp [yulList] at ok
  rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl
  · exact yul_clear_16777240
  · exact yul_clear_16900321
  · exact yul_clear_18412681
  · exact yul_clear_18800896
  · exact yul_clear_38576521
  · exact yul_clear_38950081
  · exact yul_clear_39137536
  · exact yul_clear_39144160
  · exact yul_clear_51423241
  · exact yul_clear_51854401
  · exact yul_clear_52070656
  · exact yul_clear_58997761
  · exact yul_clear_59228416
  · exact yul_clear_63218401
  · exact yul_clear_65141041
  · exact yul_clear_66113161
  · exact yul_clear_66601921
  · exact yul_clear_66846976
  · exact yul_clear_33751328
  · exact yul_clear_35751968
  · exact yul_clear_36773888
  · exact yul_clear_37601792
  · exact yul_clear_75595808
  · exact yul_clear_77078528
  · exact yul_clear_78275072
  · exact yul_clear_102760448
  · exact yul_clear_104141312
  · exact yul_clear_104487968
  · exact yul_clear_118456832
  · exact yul_clear_118826528
  · exact yul_clear_125960192
  · exact yul_clear_126341408
  · exact yul_clear_130185248
  · exact yul_clear_132128768
  · exact yul_clear_133693952
  · exact yul_clear_134086688
  · exact yul_clear_67502656
  · exact yul_clear_71503936
  · exact yul_clear_71571601
  · exact yul_clear_73547776
  · exact yul_clear_151191616
  · exact yul_clear_154157056
  · exact yul_clear_205520896
  · exact yul_clear_208975936
  · exact yul_clear_237653056
  · exact yul_clear_252682816
  · exact yul_clear_260370496
  · exact yul_clear_264257536
  · exact yul_clear_268173376
  · exact yul_clear_268304401
  · exact yul_clear_268402696

#print axioms yul_clear_16777240
#print axioms yul_clear_16900321
#print axioms yul_clear_18412681
#print axioms yul_clear_18800896
#print axioms yul_clear_38576521
#print axioms yul_clear_38950081
#print axioms yul_clear_39137536
#print axioms yul_clear_39144160
#print axioms yul_clear_51423241
#print axioms yul_clear_51854401
#print axioms yul_clear_52070656
#print axioms yul_clear_58997761
#print axioms yul_clear_59228416
#print axioms yul_clear_63218401
#print axioms yul_clear_65141041
#print axioms yul_clear_66113161
#print axioms yul_clear_66601921
#print axioms yul_clear_66846976
#print axioms yul_clear_33751328
#print axioms yul_clear_35751968
#print axioms yul_clear_36773888
#print axioms yul_clear_37601792
#print axioms yul_clear_75595808
#print axioms yul_clear_77078528
#print axioms yul_clear_78275072
#print axioms yul_clear_102760448
#print axioms yul_clear_104141312
#print axioms yul_clear_104487968
#print axioms yul_clear_118456832
#print axioms yul_clear_118826528
#print axioms yul_clear_125960192
#print axioms yul_clear_126341408
#print axioms yul_clear_130185248
#print axioms yul_clear_132128768
#print axioms yul_clear_133693952
#print axioms yul_clear_134086688
#print axioms yul_clear_67502656
#print axioms yul_clear_71503936
#print axioms yul_clear_71571601
#print axioms yul_clear_73547776
#print axioms yul_clear_151191616
#print axioms yul_clear_154157056
#print axioms yul_clear_205520896
#print axioms yul_clear_208975936
#print axioms yul_clear_237653056
#print axioms yul_clear_252682816
#print axioms yul_clear_260370496
#print axioms yul_clear_264257536
#print axioms yul_clear_268173376
#print axioms yul_clear_268304401
#print axioms yul_clear_268402696
#print axioms yul_clear

end FiveSeedForest
