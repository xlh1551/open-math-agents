import XeranthemumMark

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem xer_layers (S : Finset ℕ) (m n H : ℕ) (pos : 0<H) (le : m≤n) :
    (XerGaps m n H H S → (n-m+2*H)^2<9*2^S.card*H^2) ∧
    (XerGaps m n (2*H) H S → (n-m+3*H)^2<18*2^S.card*H^2) := by
  induction S using Finset.strongInductionOn generalizing m n H with
  | _ S ih =>
    by_cases short : n<m+H
    · have pw : 1≤2^S.card := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      have bd := Nat.mul_le_mul_right (H^2) pw
      constructor
      · intro _
        have sq := Nat.pow_lt_pow_left (by omega : n-m+2*H<3*H) (by decide : (2:ℕ)≠0)
        nlinarith only [sq,bd]
      intro _
      have sq := Nat.pow_lt_pow_left (by omega : n-m+3*H<4*H) (by decide : (2:ℕ)≠0)
      nlinarith only [sq,bd,Nat.zero_le (H^2)]
    constructor
    · intro marks
      obtain ⟨i,mem,tail⟩ := xer_left marks (by omega)
      have bound := (ih _ (erase_ssubset mem) (m+H) n H pos (by omega)).2 tail
      rw [show n-m+2*H=n-(m+H)+3*H by omega,←card_erase_add_one mem,pow_succ]
      exact bound.trans_eq (by ring)
    intro marks
    obtain ⟨i,mem,tail⟩ := xer_right marks (by omega)
    have bound := (ih _ (erase_ssubset mem) m (n-H) (2*H) (by omega) (by omega)).1 tail
    rw [show n-m+3*H=n-H-m+2*(2*H) by omega,←card_erase_add_one mem,pow_succ]
    exact bound.trans_eq (by ring)

theorem xer_size {S : Finset ℕ} (pos : 0<H) (marks : XerMarked L H S) :
    (L+3*H)^2<18*2^S.card*H^2 := by
  simpa only [Nat.sub_zero] using (xer_layers S 0 L H pos (Nat.zero_le _)).2 (xer_gaps marks)

#print axioms xer_layers
#print axioms xer_size

end FiveSeedForest
