import YamCompare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yam_next (H : Yam d j h m q) (val : q=2^(m-2)+z)
    (zp : 0<z) (close : z^4≤2^(m-2))
    (sum : N+z^2=8*(2^(m-2))^2+4*2^(m-2)*z)
    (pv : p+N+1=2^h*(8*(2^(m-2))^2)) :
    ∃ i, (d-1)/2^i+z^3=2*2^(m-2)*(p+1) := by
  let W := 2^(m-2)
  let B := 2*W*N+z^3
  let v := 4+3*(m-2)
  have wp : 0<W := by unfold W;positivity
  have mp := H.high
  have rp : 2^v=16*W^3 := by
    unfold v W
    rw [pow_add,mul_comm 3 (m-2),pow_mul]
    rfl
  obtain ⟨bp,lo,hi⟩ := yam_compare wp zp close sum (show B=2*W*N+z^3 from rfl)
  change q=W+z at val
  rw [←rp,←val] at lo hi
  have eq := H.readMore v (B-1) (by unfold v;omega) lo (by rw [Nat.sub_add_cancel bp];exact hi)
  rw [rp,add_assoc,Nat.sub_add_cancel bp] at eq
  change p+N+1=2^h*(8*W^2) at pv
  refine ⟨j-h-v,?_⟩
  change (d-1)/2^(j-h-v)+z^3=2*W*(p+1)
  unfold B at eq
  nlinarith only [eq,congrArg (2*W*·) pv]

#print axioms yam_next

end FiveSeedForest
