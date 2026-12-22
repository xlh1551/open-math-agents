import HeatherTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem heather_table (eq : Q%8=1) (bound : Q≤64801) : heatherTest Q=true := by
  let i : Fin 901 := ⟨Q/8%901,by omega⟩
  let a := Q/8/901
  have rep : Q=1+8*(a*901+i.val) := by
    change Q=1+8*(Q/8/901*901+Q/8%901)
    omega
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by unfold a;omega
  rw [rep]
  rcases cases with h|h|h|h|h|h|h|h|h <;> rw [h]
  · exact heather_row0 i
  · exact heather_row1 i
  · exact heather_row2 i
  · exact heather_row3 i
  · exact heather_row4 i
  · exact heather_row5 i
  · exact heather_row6 i
  · exact heather_row7 i
  · exact heather_row8 i

theorem heather_finite (eight : d%8=1) (legal : Ivy (d-1)) (wide : 4112≤w)
    (eq : Q%8=1) (bound : Q≤64801) (inv : Q*d ≡ 1 [MOD 2^w]) :
    Q=1 ∨ Q=17 ∨ Q=257 ∨ Q=273 ∨ Q=4097 ∨ Q=4161 ∨ Q=4369 ∨ Q=4641 ∨ Q=4681 := by
  have ok := heather_table eq bound
  simp only [heatherTest,Bool.or_eq_true,beq_iff_eq] at ok
  rcases ok with choices|go
  · tauto
  obtain ⟨z,word,id⟩ := yucca_strip legal eight
  have main : 0*d^2+1 ≡ d*Q [MOD 2^w] := by rw [zero_mul,zero_add,mul_comm];exact inv.symm
  have room : 8*2^(4*21)∣2^w := by
    rw [show (8:ℕ)=2^3 by decide,←pow_add]
    exact pow_dvd_pow 2 (by omega)
  exact (dill_tail main go room word id).elim

#print axioms heather_table
#print axioms heather_finite

end FiveSeedForest
