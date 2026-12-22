import WallwortPolynomial

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q Y C W a b : ℤ}

theorem ww_coeffs (le : l≤u) (small : |Q|≤2^u) (base : |Y|≤2^u)
    (bound : |W|≤2^p) (start : |C|≤2^p) (ca : |a|≤2^p) (cb : |b|≤2^p) :
    |2^l*a*b|≤2^(u+2*p+2) ∧
    |(2^(l+1)*C+W*Q)*a|≤2^(u+2*p+2) ∧
    |2^l*C^2+W*Q*C+W^2*Y|≤2^(u+2*p+2) := by
  have pow (n : ℕ) : |(2:ℤ)^n|≤2^n := (abs_of_pos (by positivity)).le
  have wc := crocus_prod bound small
  refine ⟨(crocus_prod (crocus_prod (pow l) ca) cb).trans (crocus_pow (by omega)),?_,?_⟩
  · have h := crocus_sum (crocus_prod (pow (l+1)) start) wc
    exact (crocus_prod h ca).trans (crocus_pow (by omega))
  have cc := crocus_prod start start
  have ww := crocus_prod bound bound
  rw [←sq] at cc ww
  have h := crocus_sum (crocus_prod (pow l) cc) (crocus_prod wc start)
  exact (crocus_sum h (crocus_prod ww base)).trans (crocus_pow (by omega))

#print axioms ww_coeffs

end FiveSeedForest
