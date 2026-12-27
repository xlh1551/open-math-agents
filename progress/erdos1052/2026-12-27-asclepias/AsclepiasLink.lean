import AsclepiasData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p : ℕ} {S : Finset ℕ}

theorem asc_link (D : Data n S) (tp : p.Prime) (big : 13≤p) (res : p%6=1)
    (seed : ArnSeed n S p) (comp : ¬(arnU p).Prime) :
    arnForest n S p∈ascCandidates S p := by
  have eq := arn_identity seed.odd
  have gt : 1<arnU p := by
    have := Nat.pow_le_pow_right (by decide : 0<2) big
    omega
  obtain ⟨r,rp,rd,mod,pay⟩ := aph_paid D seed.base big seed.odd eq
  refine asc_mem.mpr ⟨asc_pool_data D seed,D.shape,tp,big,res,gt,comp,(arn_squarefree D seed).1,
    arn_clean seed,asc_pay_data D seed,?_,r,asc_root_data D seed rp rd,rd,mod,pay⟩
  intro q qm qd
  have qp := (asc_pool.mp (asc_pool_data D seed qm)).2.1
  exact (aph_factor D seed.base tp seed.odd eq qp qd).2.2

theorem asc_witness (D : Data n S) (large : 17≤padicValNat 2 n) :
    let e := padicValNat 2 n
    let K := oddCost S (sourceForest n S 2)
    ∃ p : ℕ,p≤e ∧ (ascCandidates S p).Nonempty ∧ e≤p^(2^(K-1)) := by
  intro e K
  obtain ⟨p,le,tp,big,res,seed,comp,size⟩ := arn_witness D large
  exact ⟨p,le,⟨_,asc_link D tp big res seed comp⟩,size⟩

#print axioms asc_link
#print axioms asc_witness

end FiveSeedForest
