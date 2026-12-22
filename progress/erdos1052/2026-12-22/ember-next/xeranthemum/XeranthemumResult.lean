import XeranthemumCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {S : Finset ℕ}

theorem xer_piece_count (bad : PoppyBad e d)
    (which : x=2^bayWidth d-d ∨ x=d-1 ∨ x=d)
    (pieces : XerPieces x (bayWidth d-bayHeight d) p S) :
    XerCount e d p S.card :=
  xer_count bad (fun room => xer_pieces bad room which pieces)

theorem xer_mismatch_count (bad : PoppyBad e d)
    (which : x=2^bayWidth d-d ∨ x=d-1 ∨ x=d) (pos : 0<p) :
    XerCount e d p (xerMismatch x (bayWidth d-bayHeight d) p).card :=
  xer_count bad (fun room => xer_mismatch bad room which pos rfl)

theorem xer_error_count (bad : PoppyBad e d)
    (which : x=2^bayWidth d-d ∨ x=d-1 ∨ x=d) (pos : 0<p)
    (pattern : ℕ → Bool) (per : ∀ i : ℕ,i+p<bayWidth d-bayHeight d → pattern i=pattern (i+p)) :
    XerCount e d p (xerErrors x (bayWidth d-bayHeight d) pattern).card :=
  xer_count bad (fun room => xer_errors bad room which pos rfl pattern per)

theorem xer_support_count {W C : ℤ} {c : ℕ → ℤ} (bad : PoppyBad e d)
    (pos : 1≤W) (odd : W%2=1) (bound : |W|≤2^p) (start : |C|≤2^p)
    (coeff : ∀ i<bayWidth d-bayHeight d, |c i|≤2^p)
    (dvd : (2:ℤ)^(bayWidth d-bayHeight d)∣W*((2^bayWidth d-d:ℕ):ℤ)-
      xerPartial C c (bayWidth d-bayHeight d)) :
    XerCount e d p (xerSupport (bayWidth d-bayHeight d) c).card :=
  xer_count bad (fun room => xer_sparse bad room rfl pos odd bound start coeff dvd)

#print axioms xer_piece_count
#print axioms xer_mismatch_count
#print axioms xer_error_count
#print axioms xer_support_count

end FiveSeedForest
