import QuillPower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option exponentiation.threshold 40000

theorem quill_near (pos : 0<N) :
    (poppyPairs N 1 1).card^18≤2^540*N^5 := by
  have count := quill_estimate N 1 1 0 (by decide) (by intros;omega)
  exact quill_power (r:=18) (k:=1) (c:=5) (d:=5) pos count (by decide) (by omega)

theorem quill_six (pos : 0<N) :
    (poppyPairs N 1 6).card^36≤2^1080*N^35 := by
  have count := quill_estimate N 1 6 (5*Nat.log 2 N/2) (by decide) (by intros;omega)
  exact quill_power (r:=18) (k:=2) (c:=5) (d:=35) pos count (by decide) (by omega)

theorem quill_wide (pos : 0<N) :
    (poppyPairs N 6 37).card^216≤2^6480*N^215 := by
  have count := quill_estimate N 6 37 (31*Nat.log 2 N/12) (by decide) (by intros;omega)
  exact quill_power (r:=18) (k:=12) (c:=5) (d:=215) pos count (by decide) (by omega)

theorem quill_widest (pos : 0<N) :
    (poppyPairs N 5 31).card^1225≤2^36750*N^1224 := by
  have count := quill_estimate N 5 31 (13*Nat.log 2 N/5) (by decide) (by intros;omega)
  exact quill_power (r:=245) (k:=5) (c:=68) (d:=1224) pos count (by decide) (by omega)

#print axioms quill_near
#print axioms quill_six
#print axioms quill_wide
#print axioms quill_widest

end FiveSeedForest
