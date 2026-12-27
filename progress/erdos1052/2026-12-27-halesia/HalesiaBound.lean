import HalesiaReach
import HalesiaRowsA
import HalesiaRowsB
import HalesiaRowsC
import HalesiaRowsD

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hls_table (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) :
    hlsAll (bayHeight d%60)=true := by
  obtain ⟨big,_,phase⟩ := nym_data bad H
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
  · exact hls_search_1
  · exact hls_search_13
  · exact hls_search_17
  · exact hls_search_29
  · exact hls_search_37
  · exact hls_search_41
  · exact hls_search_49
  · exact hls_search_53

theorem hls_gap (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 34≤t) :
    39≤t := by
  by_contra! small
  obtain ⟨lo,hi,_⟩ := yus_seed H
  let i := jsnTop d (bayWidth d) (bayHeight d) 2-4
  have il : i<4 := by unfold i;omega
  have eq : 4+i=jsnTop d (bayWidth d) (bayHeight d) 2 := by unfold i;omega
  have path := hls_tree bad H rfl (znb_avoid bad H (by omega)) tp
    (le_refl 2) (by omega) 35 (by omega)
  have check := hls_table bad H
  rw [hlsAll,List.all_eq_true] at check
  have hit := check i (List.mem_range.mpr il)
  rw [eq,path] at hit
  contradiction

open FiveNoFive FiveSuccessorCatalog

theorem hls_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    let δ := 2*padicValNat 2 n-(4*bayHeight d+2*bayWidth d)
    let t := δ/2+3
    let k := ercDepth t (padicValNat 2 n)
    let a := t/2
    72≤δ ∧ (2^k+1)*2^(bayWidth d-bayHeight d)≤2^k*(2^bayWidth d-d) ∧
    2^a*(2^bayWidth d-d)<(2^(a+1)-1)*2^(bayWidth d-bayHeight d) := by
  intro δ t k a
  have old := glt_width D free bad upper
  refine ⟨?_,old.2⟩
  obtain ⟨m,T,f,x,q,H⟩ := endive_data D free bad upper
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  unfold elmDistance at sc off
  have gap : 62≤δ := old.1
  have eq : t=T := by unfold t δ;omega
  have later := hls_gap fail H (by unfold t at eq;omega)
  unfold t at eq
  omega

theorem hls_distance {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    4*bayHeight d+2*bayWidth d+72≤2*padicValNat 2 n := by
  have gap := (hls_width D free bad upper).1
  omega

#print axioms hls_table
#print axioms hls_gap
#print axioms hls_width
#print axioms hls_distance

end FiveSeedForest
