import IsatisRowsA
import IsatisRowsB
import IsatisRowsC
import IsatisRowsD

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ist_table (bad : PoppyBad e d)
    (H : IstData e d (bayWidth d) (bayHeight d) u m q) :
    istAll (bayHeight d%60)=true := by
  have big := H.height
  have phase := H.phase
  have hp : 5<bayHeight d := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h
    omega
  have prime : (bayHeight d).Prime := by
    obtain ⟨n,S,D,free,rfl,_⟩ := bad
    exact (camellia_leaf D free).2.1
  have three : ¬3∣bayHeight d := by
    intro dv
    rcases (Nat.dvd_prime prime).mp dv with a|a <;> omega
  have five : ¬5∣bayHeight d := by
    intro dv
    rcases (Nat.dvd_prime prime).mp dv with a|a <;> omega
  have table : ∀ i : Fin 60, i.val%4=1 → ¬3∣i.val → ¬5∣i.val →
      i.val=1 ∨ i.val=13 ∨ i.val=17 ∨ i.val=29 ∨ i.val=37 ∨ i.val=41 ∨ i.val=49 ∨ i.val=53 := by decide +kernel
  have h := table ⟨bayHeight d%60,by omega⟩
    (show bayHeight d%60%4=1 by omega) (show ¬3∣bayHeight d%60 by omega)
    (show ¬5∣bayHeight d%60 by omega)
  simp only at h
  rcases h with r|r|r|r|r|r|r|r <;> rw [r]
  · exact ist_search_1
  · exact ist_search_13
  · exact ist_search_17
  · exact ist_search_29
  · exact ist_search_37
  · exact ist_search_41
  · exact ist_search_49
  · exact ist_search_53

theorem ist_gap (bad : PoppyBad e d) (H : IstData e d (bayWidth d) (bayHeight d) u m q) :
    44≤m := by
  by_contra! small
  obtain ⟨lo,hi⟩ := ist_seed H
  have deep := H.deep
  let i := jsnTop d (bayWidth d) (bayHeight d) 2-4
  have il : i<4 := by unfold i;omega
  have eq : 4+i=jsnTop d (bayWidth d) (bayHeight d) 2 := by unfold i;omega
  have path := ist_tree bad H rfl (le_refl 2) (by omega) 41 (by omega)
  have check := ist_table bad H
  rw [istAll,List.all_eq_true] at check
  have hit := check i (List.mem_range.mpr il)
  rw [eq,path] at hit
  contradiction

theorem ist_lower (bad : PoppyBad e d) (side : 2*bayWidth d≤e) :
    4*bayHeight d+2*bayWidth d+84≤2*e := by
  by_contra! small
  obtain ⟨u,m,q,H,lt⟩ := ist_data bad side small
  have := ist_gap bad H
  omega

open FiveNoFive FiveSuccessorCatalog

theorem ist_distance {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    4*bayHeight d+2*bayWidth d+72≤2*padicValNat 2 n := by
  rcases lt_or_ge (padicValNat 2 n) (2*bayWidth d) with up|low
  · exact hls_distance D free bad up
  have := ist_lower ⟨n,S,D,free,rfl,bad⟩ low
  omega

theorem ist_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (near : padicValNat 2 n+Nat.log 2 (padicValNat 2 n)≤2*bayWidth d+87) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  have := ist_distance D free bad
  omega

#print axioms ist_table
#print axioms ist_gap
#print axioms ist_lower
#print axioms ist_distance
#print axioms ist_height

end FiveSeedForest
