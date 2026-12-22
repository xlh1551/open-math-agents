import DaffodilFields

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem daffodil_base (bad : PoppyBad e d) :
    ∃ l q C, DaffodilData (bayWidth d) l (bayWidth d-bayHeight d+1) (poppyWidth e d/2)
      (2^bayWidth d-d) (2^(bayWidth d-bayHeight d+1)-(2^bayWidth d-d)) q q C := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨q,C,m,side,res,_,ou,scale,sm⟩ := dill_data D free fail
  have high : 3≤bayHeight d := by
    obtain ⟨_,ph,oh⟩ := camellia_leaf D free
    have := ph.two_le
    have := Nat.odd_iff.mp oh
    omega
  obtain ⟨l,H⟩ := daffodil_side side high (by omega) sm scale (fern_candidate D free)
    res (lantana_near D free fail)
  unfold poppyWidth
  rw [←scale,show 2*m/2=m by omega]
  exact ⟨l,q,C,H⟩

theorem daffodil_digits {W : ℕ} (bad : PoppyBad e d)
    (odd : W%2=1) (cap : W≤2^p) :
    let L := bayWidth d-bayHeight d+p+1
    let f := poppyWidth e d/2+2*p
    let U := W*(2^bayWidth d-d)
    let n := xyrisBits U
    let r := xyrisBits (2^L-U)
    2*L≤n*(n+1)+4*f+2 ∧ L≤4*f+3+(f+3)*r+2*r^2 := by
  obtain ⟨l,q,C,H⟩ := daffodil_base bad
  have scaled := daffodil_multiply H odd cap
  rw [show bayWidth d-bayHeight d+1+p=bayWidth d-bayHeight d+p+1 by omega] at scaled
  exact ⟨daffodil_ones scaled,daffodil_raw scaled⟩

theorem daffodil_complement (sum : x+y+1=2^j) :
    xyrisBits x+xyrisBits y=j := by
  induction j generalizing x y with
  | zero =>
    rw [show x=0 by omega,show y=0 by omega,xyris_zero]
  | succ j ih =>
    rw [pow_succ] at sum
    have low := ih (x := x/2) (y := y/2) (by omega)
    have bits (n : ℕ) : xyrisBits n=xyrisBits (n/2)+n%2 := by
      by_cases nil : n=0
      · simp [nil]
      rw [xyrisBits,if_neg nil]
    rw [bits x,bits y];omega

#print axioms daffodil_base
#print axioms daffodil_digits
#print axioms daffodil_complement

end FiveSeedForest
