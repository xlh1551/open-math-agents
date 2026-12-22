import HibiscusStart

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 12000000

theorem hibiscus_through59 : hibiscusGrid 44 15=true := by decide +kernel

theorem hibiscus_through60 : hibiscusGrid 59 1=true := by decide +kernel

theorem hibiscus_through140 : hibiscusGrid 60 80=true := by decide +kernel

theorem hibiscus_through208 : hibiscusGrid 140 68=true := by decide +kernel

theorem hibiscus_through264 : hibiscusGrid 208 56=true := by decide +kernel

theorem hibiscus_through308 : hibiscusGrid 264 44=true := by decide +kernel

#print axioms hibiscus_through59
#print axioms hibiscus_through60
#print axioms hibiscus_through140
#print axioms hibiscus_through208
#print axioms hibiscus_through264
#print axioms hibiscus_through308

end FiveSeedForest
