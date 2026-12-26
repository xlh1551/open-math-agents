import XanthocerasPath

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 24000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem xct_clear_4596736 : nemClear 4596736=true := by decide +kernel
theorem xct_clear_9634816 : nemClear 9634816=true := by decide +kernel
theorem xct_clear_9641401 : nemClear 9641401=true := by decide +kernel
theorem xct_clear_12845056 : nemClear 12845056=true := by decide +kernel
theorem xct_clear_16516096 : nemClear 16516096=true := by decide +kernel
theorem xct_clear_19572080 : nemClear 19572080=true := by decide +kernel

theorem xct_clear (ok : xctList N=true) : nemClear N=true := by
  simp [xctList] at ok
  rcases ok with rfl|rfl|rfl|rfl|rfl|rfl
  · exact xct_clear_4596736
  · exact xct_clear_9634816
  · exact xct_clear_9641401
  · exact xct_clear_12845056
  · exact xct_clear_16516096
  · exact xct_clear_19572080

theorem xct_avoid (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (i : ℕ) (deep : i≤m) : xctHit t i (jsnBottom q m i)=false := by
  by_contra! nope
  have hit : xctHit t i (jsnBottom q m i)=true := by simpa using nope
  simp only [xctHit,Bool.and_eq_true,beq_iff_eq] at hit
  obtain ⟨⟨rfl,dv⟩,ok⟩ := hit
  apply nem_no bad H (by omega) deep _ (xct_clear ok)
  change jsnBottom q m (t+10)=2048*(jsnBottom q m (t+10)/2048)
  omega

theorem xct_gap (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t) :
    27≤t := by
  by_contra! small
  obtain ⟨lo,hi,_⟩ := yus_seed H
  let i := jsnTop d (bayWidth d) (bayHeight d) 2-4
  have il : i<4 := by unfold i;omega
  have eq : 4+i=jsnTop d (bayWidth d) (bayHeight d) 2 := by unfold i;omega
  have path := xct_tree bad H rfl (xct_avoid bad H tp) tp (by omega)
    (le_refl 2) (by omega) 23 (by omega)
  have check := xct_table bad H
  rw [xctAll,List.all_eq_true] at check
  have hit := check i (List.mem_range.mpr il)
  rw [eq,path] at hit
  contradiction

open FiveNoFive FiveSuccessorCatalog

theorem xct_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    let δ := 2*padicValNat 2 n-(4*bayHeight d+2*bayWidth d)
    let t := δ/2+3
    let k := wlwDepth t (padicValNat 2 n)
    let a := t/2
    48≤δ ∧ (2^k+1)*2^(bayWidth d-bayHeight d)≤2^k*(2^bayWidth d-d) ∧
    2^a*(2^bayWidth d-d)<(2^(a+1)-1)*2^(bayWidth d-bayHeight d) := by
  intro δ t k a
  have old := wlw_width D free bad upper
  refine ⟨?_,old.2⟩
  obtain ⟨m,T,f,x,q,H⟩ := endive_data D free bad upper
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  unfold elmDistance at sc off
  have gap : 44≤δ := old.1
  have eq : t=T := by unfold t δ;omega
  have later := xct_gap fail H (by unfold t at eq;omega)
  unfold t at eq
  omega

theorem xct_distance {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    4*bayHeight d+2*bayWidth d+48≤2*padicValNat 2 n := by
  have gap := (xct_width D free bad upper).1
  omega

#print axioms xct_clear_4596736
#print axioms xct_clear_9634816
#print axioms xct_clear_9641401
#print axioms xct_clear_12845056
#print axioms xct_clear_16516096
#print axioms xct_clear_19572080
#print axioms xct_clear
#print axioms xct_avoid
#print axioms xct_gap
#print axioms xct_width
#print axioms xct_distance

end FiveSeedForest
