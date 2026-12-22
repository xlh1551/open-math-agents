import ElderTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {r : ℤ}

theorem elder_table (pos : 0<t) (top : t≤16) (sm : |r|≤180) : elderCheck t r=true := by
  have le := abs_le.mp sm
  let i : Fin 361 := ⟨(r+180).toNat,by omega⟩
  have rep : (i.val:ℤ)-180=r := by unfold i;simp;omega
  rw [←rep]
  have cases : t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact elder_row1 i
  · exact elder_row2 i
  · exact elder_row3 i
  · exact elder_row4 i
  · exact elder_row5 i
  · exact elder_row6 i
  · exact elder_row7 i
  · exact elder_row8 i
  · exact elder_row9 i
  · exact elder_row10 i
  · exact elder_row11 i
  · exact elder_row12 i
  · exact elder_row13 i
  · exact elder_row14 i
  · exact elder_row15 i
  · exact elder_row16 i

theorem elder_finite (H : ElderData e d j u t q)
    (eq : (q:ℤ)=2^u+(1-2^t*r)^2) (sm : |r|≤180) (top : t≤16) : False := by
  have ht := H.time
  have check := elder_table (by omega) top sm
  have cast : 2^u+((1-(2:ℤ)^t*r)^2).toNat=q := by
    have := sq_nonneg (1-(2:ℤ)^t*r)
    have : ((2:ℕ)^u:ℤ)+((1-(2:ℤ)^t*r)^2).toNat=q := by
      rw [Int.toNat_of_nonneg this];push_cast;exact eq.symm
    exact_mod_cast this
  simp only [elderCheck,show 2*t-1=u by omega,cast,Bool.or_eq_true,beq_iff_eq] at check
  have tail := check.resolve_left H.off
  have main : 1*d^2+2^u ≡ d*q [MOD 2^j] := by rw [one_mul];exact H.main
  have room : 1*2^(4*56)∣2^j := by rw [one_mul];exact pow_dvd_pow _ (by have := H.room;omega)
  exact dill_tail main tail room H.legal (by have := H.odd;omega)

#print axioms elder_table
#print axioms elder_finite

end FiveSeedForest
