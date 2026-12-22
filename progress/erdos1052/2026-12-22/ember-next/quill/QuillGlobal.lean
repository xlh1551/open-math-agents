import QuillDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

set_option exponentiation.threshold 40000

theorem quill_six_global (pos : 0<N) :
    ∃ E : Finset ℕ, E⊆range (N+1) ∧ E.card^36≤2^1080*N^35 ∧
      ∀ {n d : ℕ} {S : Finset ℕ}, Data n S → CamelliaFree n S d →
        let e := padicValNat 2 n
        let s := Nat.log 2 e
        e≤N → e∉E → e≤2*bayWidth d+6*s+12 → 4*bayHeight d+s≤e+15 := by
  refine ⟨poppyExponents N 1 6,?_,?_,?_⟩
  · intro e mem
    obtain ⟨⟨f,d⟩,h,rfl⟩ := mem_image.mp mem
    exact mem_range.mpr (Nat.lt_succ_of_le (poppy_mem.mp h).1)
  · exact (Nat.pow_le_pow_left card_image_le 36).trans (quill_six pos)
  intro n d S D free e s le out win
  exact poppy_outside D free le out (by rw [one_mul]; exact win)

theorem quill_wide_global (pos : 0<N) :
    ∃ E : Finset ℕ, E⊆range (N+1) ∧ E.card^216≤2^6480*N^215 ∧
      ∀ {n d : ℕ} {S : Finset ℕ}, Data n S → CamelliaFree n S d →
        let e := padicValNat 2 n
        let s := Nat.log 2 e
        e≤N → e∉E → 6*e≤12*bayWidth d+37*s+72 → 4*bayHeight d+s≤e+15 := by
  refine ⟨poppyExponents N 6 37,?_,?_,?_⟩
  · intro e mem
    obtain ⟨⟨f,d⟩,h,rfl⟩ := mem_image.mp mem
    exact mem_range.mpr (Nat.lt_succ_of_le (poppy_mem.mp h).1)
  · exact (Nat.pow_le_pow_left card_image_le 216).trans (quill_wide pos)
  intro n d S D free e s le out win
  exact poppy_outside D free le out win

theorem quill_global (pos : 0<N) :
    ∃ E : Finset ℕ, E⊆range (N+1) ∧ E.card^1225≤2^36750*N^1224 ∧
      ∀ {n d : ℕ} {S : Finset ℕ}, Data n S → CamelliaFree n S d →
        let e := padicValNat 2 n
        let s := Nat.log 2 e
        e≤N → e∉E → 5*e≤10*bayWidth d+31*s+60 → 4*bayHeight d+s≤e+15 := by
  refine ⟨poppyExponents N 5 31,?_,?_,?_⟩
  · intro e mem
    obtain ⟨⟨f,d⟩,h,rfl⟩ := mem_image.mp mem
    exact mem_range.mpr (Nat.lt_succ_of_le (poppy_mem.mp h).1)
  · exact (Nat.pow_le_pow_left card_image_le 1225).trans (quill_widest pos)
  intro n d S D free e s le out win
  exact poppy_outside D free le out win

theorem quill_zero (k : ℕ) :
    ∃ M : ℕ, ∀ N≥M, k*(poppyPairs N 5 31).card≤N := by
  refine ⟨2^36750*k^1225+1,?_⟩
  intro N le
  have step := Nat.le_of_succ_le le
  have pos : 0<N := lt_of_lt_of_le (Nat.succ_pos _) le
  have small : (k*(poppyPairs N 5 31).card)^1225≤N^1225 := by
    rw [mul_pow]
    apply (Nat.mul_le_mul_left _ (quill_widest pos)).trans
    rw [←mul_assoc,mul_comm (k^1225),pow_succ' N 1224]
    exact Nat.mul_le_mul_right _ step
  by_contra! no
  exact (Nat.pow_lt_pow_left no (by decide : 1225≠0)).not_ge small

#print axioms quill_six_global
#print axioms quill_wide_global
#print axioms quill_global
#print axioms quill_zero

end FiveSeedForest
