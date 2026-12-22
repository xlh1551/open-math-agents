import PoppyDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

noncomputable def poppyExponents (N a b : ℕ) := (poppyPairs N a b).image Prod.fst

theorem poppy_outside {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (le : padicValNat 2 n≤N) (outside : padicValNat 2 n∉poppyExponents N a b) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let s := Nat.log 2 e
    a*e≤2*a*j+b*s+12*a → 4*bayHeight d+s≤e+15 := by
  intro e j s win
  by_contra! fail
  have bad : PoppyBad e d := ⟨n,S,D,free,rfl,fail⟩
  exact outside (mem_image.mpr ⟨(e,d),poppy_mem.mpr ⟨le,bad,win⟩,rfl⟩)

set_option exponentiation.threshold 30000 in
theorem poppy_global (pos : 0<N) :
    ∃ E : Finset ℕ, E⊆range (N+1) ∧ E.card^711≤2^20619*N^710 ∧
      ∀ {n d : ℕ} {S : Finset ℕ}, Data n S → CamelliaFree n S d →
        let e := padicValNat 2 n
        let s := Nat.log 2 e
        e≤N → e∉E → 3*e≤6*bayWidth d+17*s+36 → 4*bayHeight d+s≤e+15 := by
  refine ⟨poppyExponents N 3 17,?_,?_,?_⟩
  · intro e mem
    obtain ⟨⟨f,d⟩,h,rfl⟩ := mem_image.mp mem
    exact mem_range.mpr (Nat.lt_succ_of_le (poppy_mem.mp h).1)
  · exact (Nat.pow_le_pow_left card_image_le 711).trans (poppy_widest pos)
  intro n d S D free e s le out win
  exact poppy_outside D free le out win

set_option exponentiation.threshold 30000 in
theorem poppy_zero (k : ℕ) :
    ∃ M : ℕ, ∀ N≥M, k*(poppyPairs N 3 17).card≤N := by
  refine ⟨2^20619*k^711+1,?_⟩
  intro N le
  have step := Nat.le_of_succ_le le
  have pos : 0<N := lt_of_lt_of_le (Nat.succ_pos _) le
  have small : (k*(poppyPairs N 3 17).card)^711≤N^711 := by
    rw [mul_pow]
    apply (Nat.mul_le_mul_left _ (poppy_widest pos)).trans
    rw [←mul_assoc,mul_comm (k^711),pow_succ' N 710]
    exact Nat.mul_le_mul_right _ step
  by_contra! no
  exact (Nat.pow_lt_pow_left no (by decide : 711≠0)).not_ge small

#print axioms poppy_outside
#print axioms poppy_global
#print axioms poppy_zero

end FiveSeedForest
