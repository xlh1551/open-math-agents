import PoppyPower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem poppy_near (pos : 0<N) :
    (poppyPairs N 1 1).card^10≤2^290*N^3 := by
  have count := poppy_estimate N 1 1 0 (by decide) (by intros;omega)
  exact poppy_power (r:=10) (k:=1) (c:=3) (d:=3) pos count (by decide) (by omega)

theorem poppy_five (pos : 0<N) :
    (poppyPairs N 1 5).card^10≤2^290*N^9 := by
  have count := poppy_estimate N 1 5 (2*Nat.log 2 N) (by decide) (by intros;omega)
  exact poppy_power (r:=10) (k:=1) (c:=3) (d:=9) pos count (by decide) (by omega)

theorem poppy_wide (pos : 0<N) :
    (poppyPairs N 2 11).card^40≤2^1160*N^39 := by
  have count := poppy_estimate N 2 11 (9*Nat.log 2 N/4) (by decide) (by intros;omega)
  exact poppy_power (r:=10) (k:=4) (c:=3) (d:=39) pos count (by decide) (by omega)

theorem poppy_more (pos : 0<N) :
    (poppyPairs N 5 28).card^100≤2^2900*N^99 := by
  have count := poppy_estimate N 5 28 (23*Nat.log 2 N/10) (by decide) (by intros;omega)
  exact poppy_power (r:=10) (k:=10) (c:=3) (d:=99) pos count (by decide) (by omega)

set_option exponentiation.threshold 30000 in
theorem poppy_widest (pos : 0<N) :
    (poppyPairs N 3 17).card^711≤2^20619*N^710 := by
  have count := poppy_estimate N 3 17 (7*Nat.log 2 N/3) (by decide) (by intros;omega)
  exact poppy_power (r:=237) (k:=3) (c:=71) (d:=710) pos count (by decide) (by omega)

#print axioms poppy_near
#print axioms poppy_five
#print axioms poppy_wide
#print axioms poppy_more
#print axioms poppy_widest

end FiveSeedForest
