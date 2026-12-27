import JatrophaRowsA
import JatrophaRowsB

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jtr_table : jtrAll 13=true :=
  jtr_all (l:=13) jtr_h13_4 jtr_h13_5 jtr_h13_6 jtr_h13_7

theorem jtr_reject (bad : PoppyBad e d)
    (H : IstData e d (bayWidth d) (bayHeight d) u m q)
    (hl : l=bayHeight d%60) (check : jtrAll l=true) (lo : 48≤m) (hi : m≤51) (rel : u=2*m-73) : False := by
  obtain ⟨a,b⟩ := ist_seed H
  let i := jsnTop d (bayWidth d) (bayHeight d) 2-4
  have il : i<4 := by unfold i;omega
  have eq : 4+i=jsnTop d (bayWidth d) (bayHeight d) 2 := by unfold i;omega
  have path := jtr_tree bad H hl lo rel (le_refl 2) (by omega) 49 (by omega)
  rw [jtrAll,List.all_eq_true] at check
  have hit := check i (List.mem_range.mpr il)
  rw [eq,path] at hit
  contradiction

theorem jtr_exclude (bad : PoppyBad e d)
    (H : IstData e d (bayWidth d) (bayHeight d) u m q)
    (l : bayHeight d%60=13) (lo : 48≤m) (hi : m≤51) (rel : u=2*m-73) : False :=
  jtr_reject (l:=13) bad H l.symm jtr_table lo hi rel

#print axioms jtr_table
#print axioms jtr_reject
#print axioms jtr_exclude

end FiveSeedForest
