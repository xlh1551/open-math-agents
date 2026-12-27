import BartoniaResult

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n M A L : ℕ} {S : Finset ℕ}

theorem bto_bound (D : Data n S) (large : 17≤padicValNat 2 n)
    (cap : oddCost S (sourceForest n S 2)≤M)
    (small : 65*3^(M+4)<(2*A+1)^6) :
    ∃ p : ℕ,p≤padicValNat 2 n ∧ p.Prime ∧ 31≤p ∧ p%6=1 ∧
      ArnSeed n S p ∧ ¬(arnU p).Prime ∧ padicValNat 2 n≤p^A := by
  obtain ⟨p,le,pp,pb,pr,ps,comp,a,_,size,six⟩ := bto_complete D large
  have lim : a≤2*A := by
    by_contra! bad
    have h : 2*A+1≤a := bad
    exact small.not_ge ((Nat.pow_le_pow_left h 6).trans (six.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right cap 4)))))
  refine ⟨p,le,pp,pb,pr,ps,comp,?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  rw [←pow_mul,mul_comm A 2]
  exact size.trans (Nat.pow_le_pow_right pp.pos lim)

theorem bto_beyond (D : Data n S) (large : 17≤padicValNat 2 n)
    (cap : oddCost S (sourceForest n S 2)≤M)
    (small : 65*3^(M+4)<(2*A+1)^6)
    (exceed : L^A<padicValNat 2 n) :
    ∃ p : ℕ,L<p ∧ p≤padicValNat 2 n ∧ p.Prime ∧ 31≤p ∧ p%6=1 ∧
      ArnSeed n S p ∧ ¬(arnU p).Prime := by
  obtain ⟨p,le,pp,pb,pr,ps,comp,size⟩ := bto_bound D large cap small
  refine ⟨p,?_,le,pp,pb,pr,ps,comp⟩
  by_contra! h
  exact exceed.not_ge (size.trans (Nat.pow_le_pow_left h _))

theorem bto_twenty (D : Data n S) (large : 17≤padicValNat 2 n)
    (cap : oddCost S (sourceForest n S 2)≤20) :
    ∃ p : ℕ,p≤padicValNat 2 n ∧ p.Prime ∧ 31≤p ∧ p%6=1 ∧
      ArnSeed n S p ∧ ¬(arnU p).Prime ∧ padicValNat 2 n≤p^81 :=
  bto_bound D large cap (by decide)

#print axioms bto_bound
#print axioms bto_beyond
#print axioms bto_twenty

end FiveSeedForest
