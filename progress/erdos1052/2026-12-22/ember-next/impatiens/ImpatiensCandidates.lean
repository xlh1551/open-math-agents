import ImpatiensEight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem imp_lower (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (time : u=2*t+1) (op : Odd L) (dv : L∣120*e)
    (res : (2:ℤ)^(e/2) ≡ R [ZMOD L]) (ev : (2:ℤ)∣R)
    (ne : (q:ℤ)≠1+2*(2^t-R)^2) : 8*L<q ∨ (8:ℤ)*L<1+2*(2^t-R)^2 := by
  obtain ⟨oe,large,md⟩ := imp_modulus bad dv
  have side : KalmiaSide e d (bayWidth d) (bayHeight d) u q 1 := Or.inl ⟨rfl,H.lower⟩
  have qp : 0<q := by have := bell_quotient H;have := Nat.zero_le ((2:ℕ)^m);omega
  exact imp_gap op qp (by positivity) (kalmia_eight side oe large H.eight)
    (imp_eight_lower time ev) (imp_lower_residue H.lower time oe md res) ne

theorem imp_upper (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) (2*bayWidth d-e) t m q)
    (op : Odd L) (dv : L∣120*e) (res : (2:ℤ)^(e/2) ≡ R [ZMOD L]) (ev : (2:ℤ)∣R)
    (ne : (q:ℤ)≠2^(2*bayWidth d-e)+(1-2^t*R)^2) :
    8*L<q ∨ (8:ℤ)*L<2^(2*bayWidth d-e)+(1-2^t*R)^2 := by
  obtain ⟨oe,large,md⟩ := imp_modulus bad dv
  have side : KalmiaSide e d (bayWidth d) (bayHeight d) (2*bayWidth d-e) q
    (2^(2*bayWidth d-e)) := Or.inr ⟨rfl,f,x,H.hu,H.high⟩
  have qp : 0<q := by have := H.bot;have := Nat.zero_le ((2:ℕ)^m);omega
  exact imp_gap op qp (by positivity) (kalmia_eight side oe large (haw_elder bad upper H).odd)
    (imp_eight_upper H.time ev) (imp_upper_residue H.high H.hu H.time oe md res) ne

#print axioms imp_lower
#print axioms imp_upper

end FiveSeedForest
