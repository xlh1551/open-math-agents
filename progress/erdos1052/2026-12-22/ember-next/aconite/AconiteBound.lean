import AconiteWidth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem aconite_bound (bad : PoppyBad e d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) u a m q)
    (close : (q-2^(m-2))^3≤2*2^(m-2)) : 3*u≤m+1 ∧ 2^(u-1)<q-2^(m-2) := by
  obtain ⟨Y,p,v,t,n,h⟩ := aconite_data bad H close
  have := h.room
  have := h.size
  have := h.vp
  have := aconite_width h
  exact ⟨by omega,lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : u-1≤n-1)) h.lo⟩

#print axioms aconite_bound

end FiveSeedForest
