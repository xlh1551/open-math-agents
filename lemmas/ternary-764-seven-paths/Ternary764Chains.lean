import Ternary764Deeper
import Mathlib.FieldTheory.Finite.Basic
open Finset
namespace Ternary764.Forest

def simpleChain (b i : ℕ) := 2^i*(b-1)+1
def chainBound (b : ℕ) := 2^b*b+1

theorem break_chain {b : ℕ} (bp : b.Prime) (big : 3<b) :
    ¬(simpleChain b (b-1)).Prime := by
  have cp := (bp.coprime_iff_not_dvd.mpr (show ¬b∣2 from fun d =>
    (not_le_of_gt (by omega : 2<b)) (Nat.le_of_dvd (by decide) d))).symm
  have fermat := Nat.ModEq.pow_card_sub_one_eq_one bp cp
  have cong := (fermat.mul_right (b-1)).add_right 1
  have eq : 1*(b-1)+1=b := by omega
  rw [eq] at cong
  have dv := Nat.modEq_zero_iff_dvd.mp (cong.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl b)))
  have large : b < simpleChain b (b-1) := by
    have two : 2 ≤ 2^(b-1) := Nat.le_self_pow (by omega : b-1 ≠ 0) 2
    unfold simpleChain
    nlinarith [Nat.sub_add_cancel (show 1≤b by omega),Nat.mul_le_mul_right (b-1) two]
  exact fun prime => by rcases prime.eq_one_or_self_of_dvd b dv with z|z <;> omega

/-- Every prime lies at the top of a run of half-successors based at an exception. -/
theorem chain_anchor {S E : Finset ℕ}
    (primes : ∀ q∈S, q.Prime ∧ 3<q)
    (regular : ∀ q∈S, q∉E → ∃ r∈S, q+1=2*r) (q : ℕ) (qm : q∈S) :
    ∃ b∈E, b≤q ∧ q≤chainBound b := by
  have run : ∀ u∈S, ∃ b∈E, b∈S ∧ b≤u ∧ ∃ j, simpleChain b j=u ∧
      ∀ i≤j, (simpleChain b i).Prime := by
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
      intro um
      have ub := (primes u um).2
      by_cases exception : u∈E
      · have bb : simpleChain u 0=u := by unfold simpleChain; simp; omega
        exact ⟨u,exception,um,le_rfl,0,bb,fun i hi => by rw [show i=0 by omega,bb];exact (primes u um).1⟩
      obtain ⟨r,rm,eq⟩ := regular u um exception
      have lt : r<u := by omega
      obtain ⟨b,bm,bs,br,j,atR,ps⟩ := ih r lt rm
      have eqn : simpleChain b (j+1)=u := by
        unfold simpleChain at atR ⊢
        rw [pow_succ]
        nlinarith
      refine ⟨b,bm,bs,br.trans lt.le,j+1,eqn,?_⟩
      intro i hi
      by_cases old : i≤j
      · exact ps i old
      · rw [show i=j+1 by omega,eqn];exact (primes u um).1
  obtain ⟨b,bm,bs,bq,j,eq,ps⟩ := run q qm
  have endBefore : j<b-1 := by
    by_contra! late
    exact break_chain (primes b bs).1 (primes b bs).2 (ps (b-1) late)
  refine ⟨b,bm,bq,?_⟩
  rw [←eq]
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (show j≤b by omega))
    (Nat.sub_le b 1)) 1

theorem chainBound_mono : Monotone chainBound := fun _ _ h =>
  Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) h) 1

end Ternary764.Forest
