import UmbellulariaLast

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem umb_table (range : 26≤b) (cap : b<86) (phase : b%4=2) : umbRow b=true := by
  have choices : b=26 ∨ b=30 ∨ b=34 ∨ b=38 ∨ b=42 ∨ b=46 ∨ b=50 ∨ b=54 ∨ b=58 ∨ b=62 ∨ b=66 ∨ b=70 ∨ b=74 ∨ b=78 ∨ b=82 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact umb_row_26
  · exact umb_row_30
  · exact umb_row_34
  · exact umb_row_38
  · exact umb_row_42
  · exact umb_row_46
  · exact umb_row_50
  · exact umb_row_54
  · exact umb_row_58
  · exact umb_row_62
  · exact umb_row_66
  · exact umb_row_70
  · exact umb_row_74
  · exact umb_row_78
  · exact umb_row_82

theorem umb_cell (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (tr : t%4=2) (er : e%4=3)
    (repr : b=26+(t-26)%60) :
    umbCell b (bayHeight d%60) (e%60)=true := by
  have hp := (nym_data bad H).2.2
  have ep : e%6=1 := by
    obtain ⟨n,S,D,_,rfl,_⟩ := bad
    exact D.residue
  have row := umb_table (b:=b) (by omega) (by omega) (by omega)
  rw [umbRow,List.all_eq_true] at row
  let i := bayHeight d%60/4
  let j := e%60/12
  have hi : i<15 := by unfold i;omega
  have hj : j<5 := by unfold j;omega
  have h := List.all_eq_true.mp (row i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  rw [show 4*i+1=bayHeight d%60 by unfold i;omega,show 12*j+7=e%60 by unfold j;omega] at h
  exact h

theorem umb_exclude (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (tr : t%4=2) (er : e%4=3) :
    jsnTop d (bayWidth d) (bayHeight d) (t-2)≠2^(t-2) := by
  intro head
  let b := 26+(t-26)%60
  have cell := umb_cell bad H tp tr er (rfl : b=26+(t-26)%60)
  have rt : (b-2)%60=(t-2)%60 := by unfold b;omega
  have dep : min (b-4) 51 + 4 ≤ t := by unfold b;omega
  have initial := umb_periodic (extra:=false) bad H tp tr er head rfl rfl rt dep (by simp)
  simp only [umbCell,initial,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.not_eq_true'] at cell
  by_cases large : 120≤t
  · have full := umb_periodic (extra:=true) bad H tp tr er head rfl rfl rt
      (show 51+4≤t by omega) (fun _ => large)
    exact Bool.noConfusion (full.symm.trans cell.1.1)
  have path := umb_root bad H tp tr er head rfl rfl
  rcases (show t=b ∨ t=b+60 by unfold b;omega) with one|two
  · rw [one] at path
    exact Bool.noConfusion (path.symm.trans cell.1.2)
  rw [two] at path
  exact Bool.noConfusion (path.symm.trans cell.2)

#print axioms umb_table
#print axioms umb_cell
#print axioms umb_exclude

end FiveSeedForest
