import LupineTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem lup_scale (hit : (2:ℤ)^(e/2+k) ≡ R [ZMOD L])
    (md : (q:ℤ) ≡ 1+2*(2^t-(2^(e/2)))^2 [ZMOD L]) :
    (2:ℤ)^(2*k)*q ≡ 2^(2*k)+2*(2^(t+k)-R)^2 [ZMOD L] := by
  have cmp := md.mul_left (2^(2*k))
  have eq : (2:ℤ)^(2*k)*(1+2*(2^t-2^(e/2))^2)=
      2^(2*k)+2*(2^(t+k)-2^(e/2+k))^2 := by
    rw [pow_add (2:ℤ) t k,pow_add (2:ℤ) (e/2) k,mul_comm 2 k,pow_mul]
    ring
  rw [eq] at cmp
  apply cmp.trans
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact (((hit.neg.add_left (2^(t+k))).pow 2).mul_left 2).add_left _

theorem lup_residue (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (K : KnautiaData e p k b c R) (time : u=2*t+1) :
    (2:ℤ)^(2*k)*q ≡ 2^(2*k)+2*(2^(t+k)-R)^2 [ZMOD ↑(c*p)] := by
  obtain ⟨oe,_,dm⟩ := imp_modulus bad K.dv
  exact lup_scale K.hit (imp_lower_residue H.lower time oe dm (Int.ModEq.refl _))

#print axioms lup_scale
#print axioms lup_residue

end FiveSeedForest
