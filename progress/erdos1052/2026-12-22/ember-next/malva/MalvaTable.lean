import MalvaPeriod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem mlv_check_15 : mlvAll 15=true := by decide +kernel
theorem mlv_check_16 : mlvAll 16=true := by decide +kernel
theorem mlv_check_19 : mlvAll 19=true := by decide +kernel
theorem mlv_check_20 : mlvAll 20=true := by decide +kernel
theorem mlv_check_23 : mlvAll 23=true := by decide +kernel
theorem mlv_check_24 : mlvAll 24=true := by decide +kernel
theorem mlv_check_27 : mlvAll 27=true := by decide +kernel
theorem mlv_check_28 : mlvAll 28=true := by decide +kernel
theorem mlv_check_31 : mlvAll 31=true := by decide +kernel
theorem mlv_check_32 : mlvAll 32=true := by decide +kernel
theorem mlv_check_35 : mlvAll 35=true := by decide +kernel
theorem mlv_check_36 : mlvAll 36=true := by decide +kernel
theorem mlv_check_39 : mlvAll 39=true := by decide +kernel
theorem mlv_check_40 : mlvAll 40=true := by decide +kernel
theorem mlv_check_43 : mlvAll 43=true := by decide +kernel
theorem mlv_check_44 : mlvAll 44=true := by decide +kernel
theorem mlv_check_47 : mlvAll 47=true := by decide +kernel
theorem mlv_check_48 : mlvAll 48=true := by decide +kernel
theorem mlv_check_51 : mlvAll 51=true := by decide +kernel
theorem mlv_check_52 : mlvAll 52=true := by decide +kernel
theorem mlv_check_55 : mlvAll 55=true := by decide +kernel
theorem mlv_check_56 : mlvAll 56=true := by decide +kernel
theorem mlv_check_59 : mlvAll 59=true := by decide +kernel
theorem mlv_check_60 : mlvAll 60=true := by decide +kernel
theorem mlv_check_63 : mlvAll 63=true := by decide +kernel
theorem mlv_check_64 : mlvAll 64=true := by decide +kernel
theorem mlv_check_67 : mlvAll 67=true := by decide +kernel
theorem mlv_check_68 : mlvAll 68=true := by decide +kernel
theorem mlv_check_71 : mlvAll 71=true := by decide +kernel
theorem mlv_check_72 : mlvAll 72=true := by decide +kernel
theorem mlv_check_75 : mlvAll 75=true := by decide +kernel
theorem mlv_check_76 : mlvAll 76=true := by decide +kernel
theorem mlv_check_79 : mlvAll 79=true := by decide +kernel
theorem mlv_check_80 : mlvAll 80=true := by decide +kernel
theorem mlv_check_83 : mlvAll 83=true := by decide +kernel
theorem mlv_check_84 : mlvAll 84=true := by decide +kernel
theorem mlv_check_87 : mlvAll 87=true := by decide +kernel
theorem mlv_check_88 : mlvAll 88=true := by decide +kernel
theorem mlv_check_91 : mlvAll 91=true := by decide +kernel
theorem mlv_check_92 : mlvAll 92=true := by decide +kernel
theorem mlv_check_95 : mlvAll 95=true := by decide +kernel
theorem mlv_check_96 : mlvAll 96=true := by decide +kernel
theorem mlv_check_99 : mlvAll 99=true := by decide +kernel
theorem mlv_check_100 : mlvAll 100=true := by decide +kernel
theorem mlv_check_103 : mlvAll 103=true := by decide +kernel
theorem mlv_check_104 : mlvAll 104=true := by decide +kernel
theorem mlv_check_107 : mlvAll 107=true := by decide +kernel
theorem mlv_check_108 : mlvAll 108=true := by decide +kernel
theorem mlv_check_111 : mlvAll 111=true := by decide +kernel
theorem mlv_check_112 : mlvAll 112=true := by decide +kernel
theorem mlv_check_115 : mlvAll 115=true := by decide +kernel
theorem mlv_check_116 : mlvAll 116=true := by decide +kernel
theorem mlv_check_119 : mlvAll 119=true := by decide +kernel
theorem mlv_check_120 : mlvAll 120=true := by decide +kernel
theorem mlv_check_123 : mlvAll 123=true := by decide +kernel
theorem mlv_check_124 : mlvAll 124=true := by decide +kernel
theorem mlv_check_127 : mlvAll 127=true := by decide +kernel
theorem mlv_check_128 : mlvAll 128=true := by decide +kernel

#print axioms mlv_check_15
#print axioms mlv_check_16
#print axioms mlv_check_19
#print axioms mlv_check_20
#print axioms mlv_check_23
#print axioms mlv_check_24
#print axioms mlv_check_27
#print axioms mlv_check_28
#print axioms mlv_check_31
#print axioms mlv_check_32
#print axioms mlv_check_35
#print axioms mlv_check_36
#print axioms mlv_check_39
#print axioms mlv_check_40
#print axioms mlv_check_43
#print axioms mlv_check_44
#print axioms mlv_check_47
#print axioms mlv_check_48
#print axioms mlv_check_51
#print axioms mlv_check_52
#print axioms mlv_check_55
#print axioms mlv_check_56
#print axioms mlv_check_59
#print axioms mlv_check_60
#print axioms mlv_check_63
#print axioms mlv_check_64
#print axioms mlv_check_67
#print axioms mlv_check_68
#print axioms mlv_check_71
#print axioms mlv_check_72
#print axioms mlv_check_75
#print axioms mlv_check_76
#print axioms mlv_check_79
#print axioms mlv_check_80
#print axioms mlv_check_83
#print axioms mlv_check_84
#print axioms mlv_check_87
#print axioms mlv_check_88
#print axioms mlv_check_91
#print axioms mlv_check_92
#print axioms mlv_check_95
#print axioms mlv_check_96
#print axioms mlv_check_99
#print axioms mlv_check_100
#print axioms mlv_check_103
#print axioms mlv_check_104
#print axioms mlv_check_107
#print axioms mlv_check_108
#print axioms mlv_check_111
#print axioms mlv_check_112
#print axioms mlv_check_115
#print axioms mlv_check_116
#print axioms mlv_check_119
#print axioms mlv_check_120
#print axioms mlv_check_123
#print axioms mlv_check_124
#print axioms mlv_check_127
#print axioms mlv_check_128

end FiveSeedForest
