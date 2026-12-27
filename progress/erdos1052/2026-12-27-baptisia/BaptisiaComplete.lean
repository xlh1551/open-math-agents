import BaptisiaResult

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n M A L : ℕ} {S : Finset ℕ}

-- A strict integer comparison is sufficient for either estimate.
theorem bap_bound (D : Data n S) (large : 17≤padicValNat 2 n)
    (cap : oddCost S (sourceForest n S 2)≤M)
    (small : 8*3^(M-2)<(2*A+1)^3 ∨ 3^5*4^(M-1)<(2*A+1)^5) :
    ∃ p : ℕ,p≤padicValNat 2 n ∧ p.Prime ∧ 31≤p ∧ p%6=1 ∧
      ArnSeed n S p ∧ ¬(arnU p).Prime ∧ padicValNat 2 n≤p^A := by
  obtain ⟨p,le,pp,pb,pr,ps,comp,a,_,size,cube,fifth⟩ := bap_complete D large
  have lim : a≤2*A := by
    by_contra! bad
    have h : 2*A+1≤a := bad
    rcases small with c|f
    · exact c.not_ge ((Nat.pow_le_pow_left h 3).trans (cube.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right cap 2)))))
    exact f.not_ge ((Nat.pow_le_pow_left h 5).trans (fifth.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right cap 1)))))
  refine ⟨p,le,pp,pb,pr,ps,comp,?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  rw [←pow_mul,mul_comm A 2]
  exact size.trans (Nat.pow_le_pow_right pp.pos lim)

theorem bap_beyond (D : Data n S) (large : 17≤padicValNat 2 n)
    (cap : oddCost S (sourceForest n S 2)≤M)
    (small : 8*3^(M-2)<(2*A+1)^3 ∨ 3^5*4^(M-1)<(2*A+1)^5)
    (exceed : L^A<padicValNat 2 n) :
    ∃ p : ℕ,L<p ∧ p≤padicValNat 2 n ∧ p.Prime ∧ 31≤p ∧ p%6=1 ∧
      ArnSeed n S p ∧ ¬(arnU p).Prime := by
  obtain ⟨p,le,pp,pb,pr,ps,comp,size⟩ := bap_bound D large cap small
  refine ⟨p,?_,le,pp,pb,pr,ps,comp⟩
  by_contra! h
  exact exceed.not_ge (size.trans (Nat.pow_le_pow_left h _))

theorem bap_six (D : Data n S) (large : 17≤padicValNat 2 n)
    (cap : oddCost S (sourceForest n S 2)≤6) :
    ∃ p : ℕ,p≤padicValNat 2 n ∧ p.Prime ∧ 31≤p ∧ p%6=1 ∧
      ArnSeed n S p ∧ ¬(arnU p).Prime ∧ padicValNat 2 n≤p^4 :=
  bap_bound D large cap (Or.inl (by decide))

theorem bap_twenty (D : Data n S) (large : 17≤padicValNat 2 n)
    (cap : oddCost S (sourceForest n S 2)≤20) :
    ∃ p : ℕ,p≤padicValNat 2 n ∧ p.Prime ∧ 31≤p ∧ p%6=1 ∧
      ArnSeed n S p ∧ ¬(arnU p).Prime ∧ padicValNat 2 n≤p^291 :=
  bap_bound D large cap (Or.inr (by decide))

#print axioms bap_bound
#print axioms bap_beyond
#print axioms bap_six
#print axioms bap_twenty

end FiveSeedForest
