import ZamiaCover

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zamia_large (pos : 0<D) (E : ℕ) (high : 80 ≤ Nat.log 2 N) :
    (Nat.log 2 N:ℚ)*(zamiaIndices E D N).card ≤ 22*aniseSigma (6*D)*N := by
  have np : N≠0 := by intro he; simp [he] at high
  apply (zamia_scaled pos E high (Nat.pow_log_le_self 2 np)).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg N)
  linarith [zamia_sigma pos]

theorem zamia_progression (pos : 0<D) (E N : ℕ) :
    (Nat.log 2 N:ℚ)*(zamiaIndices E D N).card ≤ 43*aniseSigma (6*D)*N := by
  have h := zamia_sigma pos
  by_cases high : 80 ≤ Nat.log 2 N
  · have np : N≠0 := by intro he; simp [he] at high
    apply (zamia_scaled pos E high (Nat.pow_log_le_self 2 np)).trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg N)
    linarith
  have le : (Nat.log 2 N:ℚ) ≤ 80 := by exact_mod_cast (by omega : Nat.log 2 N ≤ 80)
  exact mul_le_mul (by linarith) (by exact_mod_cast zamia_basic E D N)
    (Nat.cast_nonneg _) (by linarith)

noncomputable def zamiaInterval (E N : ℕ) : Finset ℕ :=
  (Ico E (E+N)).filter fun e => ∃ d, PoppyBad e d

theorem zamia_card (E N : ℕ) :
    (zamiaInterval E N).card = (zamiaIndices E 1 N).card := by
  symm
  apply card_bij (fun i _ => E+i)
  · intro i hi
    obtain ⟨lt,bad⟩ := mem_filter.mp hi
    rw [one_mul] at bad
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, Nat.add_lt_add_left (mem_range.mp lt) _⟩,bad⟩
  · intro i _ j _ eq
    exact Nat.add_left_cancel eq
  intro e he
  obtain ⟨mem,bad⟩ := mem_filter.mp he
  obtain ⟨le,lt⟩ := mem_Ico.mp mem
  refine ⟨e-E,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
  rwa [one_mul,Nat.add_sub_of_le le]

theorem zamia_interval (E N : ℕ) :
    Nat.log 2 N*(zamiaInterval E N).card ≤ 86*N := by
  have h := zamia_progression (by decide : 0<1) E N
  rw [mul_one,zamia_six,show (43:ℚ)*2=86 by norm_num] at h
  rw [zamia_card]
  exact_mod_cast h

theorem zamia_density (k N : ℕ) (large : 2^(86*k) ≤ N) (E : ℕ) :
    k*(zamiaInterval E N).card ≤ N := by
  have le := Nat.le_log_of_pow_le (by decide : 1<2) large
  have bound := (Nat.mul_le_mul_right (zamiaInterval E N).card le).trans (zamia_interval E N)
  rw [mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_left bound (by decide)

#print axioms zamia_large
#print axioms zamia_progression
#print axioms zamia_card
#print axioms zamia_interval
#print axioms zamia_density

end FiveSeedForest
