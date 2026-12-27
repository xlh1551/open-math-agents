import ArctotisRoots

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n t q f : ℕ} {S : Finset ℕ}

theorem arc_rank_pos (D : Data n S) (seed : AphSeed n S f) (big : 3≤f) (odd : Odd f) :
    0<((2^f+1 : ℕ).primeFactors.erase 3).card := by
  have three : 3∣2^f+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨u,eq⟩ := three
  have gt : 1<u := by
    have := Nat.pow_le_pow_right (by decide : 0<2) big
    omega
  have pp := Nat.minFac_prime gt.ne'
  have dv := Nat.minFac_dvd u
  have ne : u.minFac≠3 := by
    intro h
    rw [h] at dv
    apply Nat.squarefree_iff_prime_squarefree.mp (aph_squarefree D seed (by omega)) 3 Nat.prime_three
    rw [eq]
    exact Nat.mul_dvd_mul_left 3 dv
  apply card_pos.mpr
  refine ⟨u.minFac,mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pp,?_,Nat.succ_ne_zero _⟩⟩⟩
  rw [eq]
  exact dvd_mul_of_dvd_right dv _

theorem arc_branch (D : Data n S) (seed : AphSeed n S t) (big : 13≤t)
    (res : t%6=1) (qp : q.Prime) (eq : 2^t+1=3*q) :
    q∈anchorForest n S ∧ 0<oddCost S {q} ∧
      ∃ f : ℕ,t=5*f+2 ∧ 3≤f ∧ f%6=1 ∧ ¬7∣f ∧ (∀ a : ℕ,a∣f → a%6=1) ∧
        AphSeed n S f ∧ ((2^f+1 : ℕ).primeFactors.erase 3)⊆ordinaryChildren (anchorForest n S) q := by
  have ne : q≠3 := by
    have := Nat.pow_le_pow_right (by decide : 0<2) big
    omega
  have qm := arc_inside seed qp ne (by rw [eq];exact dvd_mul_left _ _)
  have shifted := (aph_shift D seed (by omega) qp eq).2
  obtain ⟨f,split,low,fr,no,seven,all⟩ := aph_split D shifted eq big res
  have ob : Odd (5*f) := Nat.odd_iff.mpr (by omega)
  have child := aph_reach D seed (by omega) qp eq split fr no
  have hit := aph_child eq split ob (dvd_mul_right 5 f)
  have eleven : 11∣q+1 := by norm_num1 at hit;omega
  have rep : 11∈S := by rcases D.shape with h|h <;> rw [h] <;> simp
  exact ⟨qm,arc_paid D rep eleven,f,split,low,fr,seven,all,child,
    arc_shifts child (aph_child eq split ob (dvd_mul_left f 5))⟩

theorem arc_single (D : Data n S) (seed : AphSeed n S t) (big : 13≤t)
    (res : t%6=1) (qp : q.Prime) (eq : 2^t+1=3*q) :
    q∈anchorForest n S ∧ 0<oddCost S {q} ∧ 0<(ordinaryChildren (anchorForest n S) q).card := by
  obtain ⟨qm,paid,f,_,low,fr,_,_,child,sub⟩ := arc_branch D seed big res qp eq
  exact ⟨qm,paid,(arc_rank_pos D child low (Nat.odd_iff.mpr (by omega))).trans_le (card_le_card sub)⟩

#print axioms arc_rank_pos
#print axioms arc_branch
#print axioms arc_single

end FiveSeedForest
