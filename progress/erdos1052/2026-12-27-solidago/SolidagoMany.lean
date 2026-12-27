import SolidagoFamily

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def SldMany (U G e j : ℕ) : Prop :=
  ∃ i : ℕ, i<15 ∧ SldFamily (3+2*i) U G e j

noncomputable def sldMany (A K U : ℕ) :=
  (range 15).biUnion (fun i => sldTail (3+2*i) 1 A K U)

theorem sld_many_card (A K U : ℕ) :
    (sldMany A K U).card≤1275*(U+1)*(A+K+1)*2^K := by
  have tot : ∑ i ∈ range 15, (3+2*i)=(255:ℕ) := by decide +kernel
  unfold sldMany
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=range 15) (fun i _ => sld_tail_card (3+2*i) 1 A K U)).trans
  simp only [mul_one,←sum_mul,←mul_sum,tot]
  exact le_rfl

theorem sld_many (bad : PoppyBad e d) (off : SldMany U G e (bayWidth d))
    (base : 7≤A) (ka : K≤A) (ub : U≤2*K) (span : G≤A+K) :
    Nat.log 2 e≤2*A+4 ∨ e∈sldMany A K U := by
  obtain ⟨i,hi,h⟩ := off
  rcases sld_family (Z:=1) (b:=5) bad h (by omega) (Nat.odd_iff.mpr (by omega))
    (by omega) (by omega) (by omega) base ka ub span with small|tail
  · exact Or.inl (by omega)
  exact Or.inr (mem_biUnion.mpr ⟨i,mem_range.mpr hi,tail⟩)

#print axioms sld_many_card
#print axioms sld_many

end FiveSeedForest
