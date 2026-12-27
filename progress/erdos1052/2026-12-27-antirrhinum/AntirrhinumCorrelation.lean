import AntirrhinumProduct

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B : Finset ℕ} {N D : ℕ}

theorem atr_absolute (ok : ∀ p∈A∪B,Nat.Prime p ∧ 8192≤p) (q : ℕ) :
    (∑ z∈alnBox q,|∏ p∈A∪B,atrFactor A B p z|) ≤ (q:ℚ)*q := by
  calc
    _ ≤ ∑ _z∈alnBox q,(1:ℚ) := by
      apply sum_le_sum
      intro z _
      rw [Finset.abs_prod]
      apply prod_le_one (fun _ _ => abs_nonneg _)
      intro p hp
      have bound := atr_abs (ok p hp).2 z
      unfold atrFactor
      split
      · rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) bound
      exact bound
    _ = _ := by simp [alnBox,card_product]

-- As in AlnusCorrelation, one prime outside the intersection gives zero.
theorem atr_signed (ok : ∀ p∈A∪B,Nat.Prime p ∧ 8192≤p) :
    (∑ z∈alnBox (∏ p∈A∪B,p), ∏ p∈A∪B,atrFactor A B p z) =
      ((∏ p∈A∪B,p : ℕ):ℚ)^2*(if A=B then (∏ p∈A,atyRate p) else 0) := by
  rw [aln_product (A∪B) (atrFactor A B) (fun p hp => (ok p hp).1)
    (fun p _ => atr_period A B p)]
  by_cases eq : A=B
  · subst B
    rw [union_self] at ok ⊢
    rw [if_pos rfl]
    calc
      _ = ∏ p∈A,(p:ℚ)^2*atyRate p := by
        apply prod_congr rfl
        intro p hp
        simp only [atrFactor,inter_self,if_pos hp]
        exact atr_square (ok p hp).2
      _ = _ := by rw [prod_mul_distrib,prod_pow,Nat.cast_prod]
  have witness : ∃ p∈A∪B,p∉A∩B := by
    by_contra! bad
    exact eq (Finset.ext fun p =>
      ⟨fun h => (mem_inter.mp (bad p (mem_union_left _ h))).2,
       fun h => (mem_inter.mp (bad p (mem_union_right _ h))).1⟩)
  obtain ⟨p,hp,miss⟩ := witness
  rw [if_neg eq,mul_zero]
  apply prod_eq_zero hp
  simp only [atrFactor,if_neg miss]
  exact atr_mean (ok p hp).2

theorem atr_correlation (ok : ∀ p∈A∪B,Nat.Prime p ∧ 8192≤p)
    (size : (∏ p∈A∪B,p)≤D^2) (room : D^2≤N) :
    (∑ z∈alnBox N,atrTerm A z*atrTerm B z) ≤
      (if A=B then (N:ℚ)^2*(∏ p∈A,atyRate p) else 0)+3*N*(D:ℚ)^2 := by
  have pos := prod_pos (s:=A∪B) (f:=fun p : ℕ => p) (fun p hp => (ok p hp).1.pos)
  have per := aln_period_prod (S:=A∪B) (f:=atrFactor A B) (fun p _ => atr_period A B p)
  have m : 0≤(if A=B then (∏ p∈A,atyRate p) else 0) := by
    split
    · exact prod_nonneg fun p hp => (aty_rate (ok p (mem_union_left _ hp)).2).1
    exact le_rfl
  have h := aln_tail pos (size.trans room) per m (Nat.cast_nonneg _)
    (atr_signed ok).le (atr_absolute ok _)
  have sz : ((∏ p∈A∪B,p : ℕ):ℚ) ≤ (D:ℚ)^2 := by exact_mod_cast size
  have tail := mul_le_mul_of_nonneg_left sz (show (0:ℚ)≤3*N by positivity)
  simp only [atr_cross]
  simpa only [mul_ite,mul_zero] using h.trans (add_le_add le_rfl tail)

#print axioms atr_absolute
#print axioms atr_signed
#print axioms atr_correlation

end FiveSeedForest
