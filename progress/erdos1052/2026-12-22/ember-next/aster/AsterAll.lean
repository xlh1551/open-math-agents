import AsterWitness

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem aster_basic {Z : ℕ} (E N : ℕ) :
    (asterWitnesses E N Z).card ≤ (N+5)/6 := by
  apply le_trans _ (card_range ((N+5)/6)).le
  apply card_le_card_of_injOn (fun e => (e-E)/6)
  · intro e he
    obtain ⟨mem,_⟩ := mem_filter.mp he
    obtain ⟨lo,hi⟩ := mem_Ico.mp mem
    exact mem_range.mpr (show (e-E)/6 < (N+5)/6 by omega)
  intro e he f hf eq
  obtain ⟨mem,n,S,d,D,_,rfl,_⟩ := mem_filter.mp he
  obtain ⟨mem',m,T,x,B,_,rfl,_⟩ := mem_filter.mp hf
  have lo := (mem_Ico.mp mem).1
  have lo' := (mem_Ico.mp mem').1
  have re := D.residue
  have rf := B.residue
  dsimp only at eq
  omega

theorem aster_all {Z : ℕ} (E : ℕ) (low : 2^t≤N) (cap : 2*Z≤t) :
    t^2*(asterWitnesses E N Z).card ≤ 6145*N*Z := by
  by_cases ne : (asterWitnesses E N Z).Nonempty
  · obtain ⟨e,he⟩ := ne
    obtain ⟨_,n,S,d,D,free,rfl,small⟩ := mem_filter.mp he
    have gap := (zephyr_witness_gap (zephyr_data D free)).1
    have large : 3≤Z := gap.trans small
    by_cases high : 252≤t
    · exact aster_witnesses E high low (by omega) cap
    have size : 2^6≤N := (Nat.pow_le_pow_right (by decide) (by omega : 6≤t)).trans low
    have b := Nat.mul_le_mul (Nat.pow_le_pow_left (show t≤252 by omega) 2)
      (aster_basic (Z:=Z) E N)
    exact b.trans ((show 252^2*((N+5)/6) ≤ 6145*N*3 by omega).trans (Nat.mul_le_mul_left _ large))
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty,mul_zero]
  exact Nat.zero_le _

#print axioms aster_basic
#print axioms aster_all

end FiveSeedForest
