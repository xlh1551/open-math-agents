import AlnusProduct
import AlnusCRT
import AlnusTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {M δ p N : ℕ} {A B : Finset ℕ} {S : ℕ → Finset (ℕ×ℕ)} {z : ℕ×ℕ}

theorem aln_absolute_product (ok : AlnReady M δ S (A∪B)) :
    ∑ z∈alnBox (∏ p∈A∪B,p), |∏ p∈A∪B, alnFactor S A B p z| ≤
      ((∏ p∈A∪B,p : ℕ):ℚ)*2^(A∪B).card := by
  have per (p : ℕ) (_ : p∈A∪B) : AlnPeriodic p (fun z => |alnFactor S A B p z|) :=
    fun _ _ l r => congrArg abs (aln_per S A B p l r)
  simp only [Finset.abs_prod]
  rw [aln_product (A∪B) (fun p z => |alnFactor S A B p z|) (fun p hp => (ok p hp).1) per]
  calc
    _ ≤ ∏ p∈A∪B, ((p:ℚ)*2) := prod_le_prod
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (fun _ hp => aln_local_abs ok hp)
    _ = _ := by rw [prod_mul_distrib,prod_const,Nat.cast_prod]

theorem aln_signed_product (ok : AlnReady M δ S (A∪B)) :
    ∑ z∈alnBox (∏ p∈A∪B,p), ∏ p∈A∪B, alnFactor S A B p z ≤
      ((∏ p∈A∪B,p : ℕ):ℚ)^2*(if A=B then alnMass A else 0) := by
  rw [aln_product (A∪B) (alnFactor S A B) (fun p hp => (ok p hp).1)
    (fun p _ => aln_per S A B p)]
  by_cases eq : A=B
  · subst B
    rw [union_self] at ok ⊢
    rw [if_pos rfl]
    calc
      _ ≤ ∏ p∈A, (p:ℚ)^2*alnDensity p := by
        apply prod_le_prod
        · intro p hp
          simp only [alnFactor,inter_self,if_pos hp]
          exact sum_nonneg fun _ _ => sq_nonneg _
        intro p hp
        simp only [alnFactor,inter_self,if_pos hp]
        exact (aln_bounds (ok p hp).2.2 (ok p hp).2.1).1
      _ = _ := by rw [prod_mul_distrib,prod_pow,Nat.cast_prod,alnMass]
  have witness : ∃ p∈A∪B, p∉A∩B := by
    by_contra! bad
    exact eq (Finset.ext fun p =>
      ⟨fun h => (mem_inter.mp (bad p (mem_union_left _ h))).2,
       fun h => (mem_inter.mp (bad p (mem_union_right _ h))).1⟩)
  obtain ⟨p,hp,miss⟩ := witness
  rw [if_neg eq,mul_zero]
  apply le_of_eq
  apply prod_eq_zero hp
  simp only [alnFactor,if_neg miss]
  exact aln_mean (ok p hp).2.2 (ok p hp).2.1

theorem aln_correlation (ha : AlnReady M δ S A) (hb : AlnReady M δ S B)
    (size : ∏ p∈A∪B,p ≤ N) :
    ∑ z∈alnBox N, alnTerm S A z*alnTerm S B z ≤
      (if A=B then (N:ℚ)^2*alnMass A else 0)+3*N*2^(A∪B).card := by
  have ok := aln_ready_union ha hb
  have pos := prod_pos (s:=A∪B) (f:=fun p : ℕ => p) (fun p hp => (ok p hp).1.pos)
  have per := aln_period_prod (S:=A∪B) (f:=alnFactor S A B) (fun p _ => aln_per S A B p)
  have m : 0≤(if A=B then alnMass A else 0) := by
    split
    · exact (aln_mass_pos ha).le
    exact le_rfl
  have h := aln_tail pos size per m (by positivity) (aln_signed_product ok) (aln_absolute_product ok)
  simp only [aln_cross]
  simpa only [mul_ite,mul_zero] using h

#print axioms aln_absolute_product
#print axioms aln_signed_product
#print axioms aln_correlation

end FiveSeedForest
