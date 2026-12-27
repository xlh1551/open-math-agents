import AlnusMoments
import AlnusBox

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {M δ p N : ℕ} {A B : Finset ℕ} {S : ℕ → Finset (ℕ×ℕ)} {z : ℕ×ℕ}

def AlnReady (M δ : ℕ) (S : ℕ → Finset (ℕ×ℕ)) (A : Finset ℕ) : Prop :=
  ∀ p∈A, p.Prime ∧ 3<p ∧ AlnHits M δ p (S p)

def alnTerm (S : ℕ → Finset (ℕ×ℕ)) (A : Finset ℕ) (z : ℕ×ℕ) : ℚ :=
  ∏ p∈A, alnW p (S p) z

def alnMass (A : Finset ℕ) : ℚ := ∏ p∈A, alnDensity p

def alnFactor (S : ℕ → Finset (ℕ×ℕ)) (A B : Finset ℕ) (p : ℕ) (z : ℕ×ℕ) : ℚ :=
  if p∈A∩B then (alnW p (S p) z)^2 else alnW p (S p) z

theorem aln_ready_union (ha : AlnReady M δ S A) (hb : AlnReady M δ S B) :
    AlnReady M δ S (A∪B) := by
  intro p hp
  exact (mem_union.mp hp).elim (ha p) (hb p)

theorem aln_mass_pos (ha : AlnReady M δ S A) : 0<alnMass A :=
  prod_pos fun p hp => (aln_density (ha p hp).2.1).1

theorem aln_per (S : ℕ → Finset (ℕ×ℕ)) (A B : Finset ℕ) (p : ℕ) :
    AlnPeriodic p (alnFactor S A B p) := by
  intro x y l r
  change x.1%p=y.1%p at l
  change x.2%p=y.2%p at r
  unfold alnFactor alnW
  rw [l,r]

theorem aln_cross (S : ℕ → Finset (ℕ×ℕ)) (A B : Finset ℕ) (z : ℕ×ℕ) :
    alnTerm S A z*alnTerm S B z=∏ p∈A∪B, alnFactor S A B p z := by
  have sub : ((A∪B).filter fun p => p∈A∩B)=A∩B := by
    ext p
    simp only [mem_filter,mem_union,mem_inter]
    tauto
  unfold alnTerm
  rw [←prod_union_inter]
  conv_lhs =>
    rhs
    rw [←sub,prod_filter]
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  unfold alnFactor
  split <;> simp [pow_two]

theorem aln_local_abs (ok : AlnReady M δ S (A∪B)) (hp : p∈A∪B) :
    ∑ z∈alnBox p, |alnFactor S A B p z| ≤ (p:ℚ)*2 := by
  obtain ⟨_,big,hits⟩ := ok p hp
  obtain ⟨_,sq,ab⟩ := aln_bounds hits big
  by_cases both : p∈A∩B
  · have clean (r : ℚ) : |r^2| = r^2 := abs_of_nonneg (sq_nonneg r)
    have pos : 0≤(p:ℚ) := by positivity
    simp only [alnFactor,if_pos both,clean]
    exact sq.trans (by linarith)
  simp only [alnFactor,if_neg both]
  rwa [mul_comm]

#print axioms aln_ready_union
#print axioms aln_mass_pos
#print axioms aln_per
#print axioms aln_cross
#print axioms aln_local_abs

end FiveSeedForest
