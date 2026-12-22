import AmaranthGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem bell_scale (bad : PoppyBad e d) (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (even : bayWidth d%2=0) :
    ∃ i k : ℕ, i%2=0 ∧ m=2*k+1 ∧ bayWidth d=u+2*i+2*k+3 ∧
      m+(bayWidth d-bayHeight d+2)+1≤u+2*i := by
  obtain ⟨_,_,big,width,fail,_⟩ := quill_facts bad
  have grow := (nerine_growth (show 361≤e by omega)).2
  have sp := H.lower.split
  have sc := H.scale
  have grade := H.grade
  have gap := H.gap
  have ou := Nat.odd_iff.mp H.odd
  have oh : bayHeight d%2=1 := by
    obtain ⟨n,S,D,free,_,_⟩ := bad
    exact Nat.odd_iff.mp (camellia_leaf D free).2.2
  unfold elmDistance at width
  refine ⟨bayHeight d-u-2,m/2,?_⟩
  omega

theorem bell_quotient (H : Sweetpea e d j h u g m q) : 2^m < 4*q := by
  have sc := H.scale
  have grade := H.grade
  have gap := H.gap
  have ou := Nat.odd_iff.mp H.odd
  have lower := ginger_low H.lower (m:=m) (by omega) (by omega)
  have eq : 2^m=2^(m-2)*4 := by
    rw [show (4:ℕ)=2^2 by decide,←pow_add,Nat.sub_add_cancel (by omega)]
  omega

theorem bell_error (H : Sweetpea e d j h u g m q) (room : m+(j-h+2)+1≤u+2*i) :
    q*(2^j-d)+1 < 2^u*(2^i)^2 := by
  have hit := Nat.mul_lt_mul_of_lt_of_lt H.upper H.lower.cap
  rw [←pow_add] at hit
  rw [←pow_mul,←pow_add,mul_comm i 2]
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) room)
  rw [pow_succ]
  have : 0 < 2^(m+(j-h+2)) := by positivity
  omega

#print axioms bell_scale
#print axioms bell_quotient
#print axioms bell_error

end FiveSeedForest
