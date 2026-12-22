import StarwortLower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α δ : ℤ} {S : ℕ → Finset ℕ}

attribute [local irreducible] quillSamples quillAll in
theorem starwort_bound (bad : PoppyBad e d) (legal : Ivy (d-1))
    (low : PeonyLower e d (bayWidth d) (bayHeight d) u q)
    (grade : g+4*bayHeight d=e+4) (oq : q%8=1)
    (scale : 2*m=u+g) (upper : q<2^m)
    (split : u=2*w+t) (odd : Odd t)
    (size : δ.natAbs≤2^L) (md : (q:ℤ) ≡ δ [ZMOD 2^w]) :
    324*Nat.log 2 (w/(g+t+1))≤16888+295*(L+5) := by
  by_cases small : w/(g+t+1)≤1
  · have := Nat.log_le_self 2 (w/(g+t+1))
    omega
  have hi := (Nat.le_div_iff_mul_le (by omega : 0<g+t+1)).mp
    (by omega : 2≤w/(g+t+1))
  have gap : g+t+3≤w := by have := odd.pos;omega
  have words := quill_sample (quinoa_path bad)
  have form := starwort_lower bad legal low grade oq scale upper words split odd size md gap
  exact quercus_quill (by omega) form (by omega)

#print axioms starwort_bound

end FiveSeedForest
