import BellflowerSquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem bell_band (bad : PoppyBad e d) (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q) :
    LantanaBand d (bayWidth d) (bayWidth d-bayHeight d) (2^bayWidth d-d) (m-2) q := by
  obtain ⟨_,_,big,width,fail,near⟩ := quill_facts bad
  have grow := (nerine_growth (show 361≤e by omega)).2
  have sp := H.lower.split
  have sc := H.scale
  have grade := H.grade
  have gap := H.gap
  have ou := Nat.odd_iff.mp H.odd
  unfold elmDistance at width
  have side : KalmiaSide e d (bayWidth d) (bayHeight d) u q 1 := Or.inl ⟨rfl,H.lower⟩
  have k : 2*(m-2)+4*bayHeight d=e+u := by omega
  have lim := nerine_limit side k (show m-2 ≤ u+Nat.log 2 e+4 by omega)
  exact (lantana_frame (r:=7) side k H.legal H.eight near (by omega)
    (by omega) (by omega) lim le_rfl).1

theorem bell_middle (bad : PoppyBad e d) (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (lo : 3*2^u+4 ≤ 4*q) (hi : 8*q ≤ 9*2^u) (T : ℕ) : q ≠ 1+2*T^2 := by
  by_cases ev : bayWidth d%2=0
  · exact bell_square bad H ev T
  have up := H.upper
  have dn := bell_quotient H
  have low : u ≤ m := by
    by_contra! small
    have lt := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+1 ≤ u by omega)
    rw [pow_succ] at lt
    omega
  have high : m ≤ u+2 := by
    by_contra! large
    have lt := Nat.pow_le_pow_right (by decide : 0 < 2) (show u+3 ≤ m by omega)
    rw [pow_add] at lt
    omega
  have sc := H.scale
  have sp := H.lower.split
  have grade := H.grade
  have ou := Nat.odd_iff.mp H.odd
  have eq : 2^u = 2^(m-2)*2 := by rw [←pow_succ,show m-2+1=u by omega]
  rw [eq] at lo hi
  exact (lantana_middle (bell_band bad H) (by omega) (by omega)).elim

#print axioms bell_band
#print axioms bell_middle

end FiveSeedForest
