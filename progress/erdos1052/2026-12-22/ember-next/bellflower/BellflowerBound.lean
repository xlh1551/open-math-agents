import BellflowerEstimate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem bell_point (bad : PoppyBad e d) (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (edge : u≤Nat.log 2 e) (res : (2:ℤ)^(e/2) ≡ R [ZMOD e]) :
    2^u < 648*R.natAbs^2 ∧ q < 723*R.natAbs^2 ∧ 2^(u+g)<2^23*R.natAbs^4 := by
  obtain ⟨v,time⟩ := H.odd
  obtain ⟨rp,oe,oq,small,hit⟩ := bell_signed bad H time edge res
  let T := ((2:ℤ)^v-R).natAbs
  have cast : ((2^v:ℕ):ℤ)=2^v := by norm_cast
  have left : 2^v ≤ T+R.natAbs := by unfold T;omega
  have right : T ≤ 2^v+R.natAbs := by
    apply Int.ofNat_le.mp
    unfold T
    rw [Int.natCast_natAbs,Nat.cast_add,cast,Int.natCast_natAbs]
    have hi := abs_sub ((2:ℤ)^v) R
    rwa [abs_of_nonneg (by positivity : (0:ℤ)≤2^v)] at hi
  have pow : 2^u=2*(2^v)^2 := by rw [time,pow_succ',mul_comm 2 v,pow_mul]
  have size : 2^v < 18*R.natAbs := by
    by_contra! large
    obtain ⟨lo,hi⟩ := bell_large rp large left right
    rw [←pow] at lo hi
    have ep := (Nat.pow_le_pow_right (by decide : 0<2) edge).trans
      (Nat.pow_log_le_self 2 (by omega : e≠0))
    have eq : q=1+2*T^2 := bell_equal oe oq small hit (by omega)
    rw [←eq] at lo hi
    exact bell_middle bad H lo hi T eq
  have le : q ≤ 1+2*T^2 := hit.le_of_lt_add (by omega)
  obtain ⟨lim,upper⟩ := bell_small size right le
  exact ⟨pow.symm ▸ lim,upper,bell_fourth H.scale (bell_quotient H) upper⟩

theorem bell_bound (bad : PoppyBad e d) (lower : 2*bayWidth d < e)
    (edge : e ≤ 2*bayWidth d+Nat.log 2 e) (res : (2:ℤ)^(e/2) ≡ R [ZMOD e]) :
    let u := e-2*bayWidth d
    let g := e+4-4*bayHeight d
    2^u < 648*R.natAbs^2 ∧ 2^(u+g)<2^23*R.natAbs^4 := by
  obtain ⟨m,q,H⟩ := sweetpea_data bad lower.le
  obtain ⟨a,_,c⟩ := bell_point bad H (by omega) res
  exact ⟨a,c⟩

#print axioms bell_point
#print axioms bell_bound

end FiveSeedForest
