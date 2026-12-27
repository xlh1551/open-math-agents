import AgeratumBlocks

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D H K L M N P T X a b c d h i j k m n p q r s t u v w x y z : ℕ}

-- A prime gap here is measured between two successive primes.
theorem agr_consecutive (K B L : ℕ) :
    ∃ p q : ℕ, B<p ∧ p.Prime ∧ q.Prime ∧ p<q ∧
      (∀ r : ℕ, p<r → r<q → ¬r.Prime) ∧ K*Nat.log 2 p+L<q-p := by
  obtain ⟨a,ba,pa⟩ := Nat.exists_infinite_primes (B+1)
  obtain ⟨A,aA,gap⟩ := agr_prime_gaps K a L
  obtain ⟨b,Ab,pb⟩ := Nat.exists_infinite_primes (A+1)
  let S := (Icc a A).filter Nat.Prime
  let T := (Icc (A+1) b).filter Nat.Prime
  have sn : S.Nonempty := ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,aA.le⟩,pa⟩⟩
  have tn : T.Nonempty := ⟨b,mem_filter.mpr ⟨mem_Icc.mpr ⟨Ab,le_rfl⟩,pb⟩⟩
  let p := S.max' sn
  let q := T.min' tn
  obtain ⟨hp,pp⟩ := mem_filter.mp (show p∈S from max'_mem _ _)
  obtain ⟨hq,pq⟩ := mem_filter.mp (show q∈T from min'_mem _ _)
  obtain ⟨ap,pA⟩ := mem_Icc.mp hp
  obtain ⟨Aq,qb⟩ := mem_Icc.mp hq
  refine ⟨p,q,by omega,pp,pq,by omega,?_,?_⟩
  · intro r pr rq prime
    rcases le_or_gt r A with le|gt
    · have h : r∈S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le⟩,prime⟩
      exact pr.not_ge (le_max' _ _ h)
    have h : r∈T := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,prime⟩
    exact rq.not_ge (min'_le _ _ h)
  have cmp := Nat.mul_le_mul_left K (Nat.log_mono_right (b:=2) pA)
  by_contra! small
  have hit := gap (q-A) (mem_Icc.mpr ⟨by omega,by omega⟩)
  rw [Nat.add_sub_of_le (by omega : A≤q)] at hit
  exact hit pq

#print axioms agr_consecutive

end FiveSeedForest
