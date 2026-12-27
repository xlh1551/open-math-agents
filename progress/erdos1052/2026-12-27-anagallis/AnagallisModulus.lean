import AnagallisCRT

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem ang_squarefree (A : Finset ℕ) (pr : ∀ p∈A,Nat.Prime p) :
    Squarefree (∏ p∈A,p) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hp ih =>
    have rest (q : ℕ) (hq : q∈A) := pr q (mem_insert_of_mem hq)
    have pp := pr p (mem_insert_self _ _)
    have co : p.Coprime (∏ q∈A,q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes pp (rest q hq)).mpr (fun eq => hp (eq.symm ▸ hq))
    rw [prod_insert hp]
    exact (Nat.squarefree_mul co).mpr ⟨pp.squarefree,ih rest⟩

theorem ang_admissible {N : ℕ} {A : Finset ℕ}
    (pr : ∀ p∈A,Nat.Prime p ∧ 3<p) (bound : (∏ p∈A,p)≤N) :
    (∏ p∈A,p)∈angGood N := by
  have pos : 0<∏ p∈A,p := prod_pos fun p hp => (pr p hp).1.pos
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,bound⟩,ang_squarefree A (fun p hp => (pr p hp).1),?_⟩
  apply Nat.Coprime.symm
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  obtain ⟨prime,gt⟩ := pr p hp
  apply Nat.Coprime.symm
  apply prime.coprime_iff_not_dvd.mpr
  intro h
  rcases prime.dvd_mul.mp (show p∣2*3 from h) with two|three
  · exact (not_le.mpr (by omega : 2<p)) (Nat.le_of_dvd (by decide) two)
  exact (not_le.mpr gt) (Nat.le_of_dvd (by decide) three)

#print axioms ang_squarefree
#print axioms ang_admissible

end FiveSeedForest
