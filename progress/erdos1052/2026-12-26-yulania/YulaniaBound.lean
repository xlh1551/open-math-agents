import YulaniaPath

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yul_avoid (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 27≤t)
    (i : ℕ) (deep : i≤m) : yulHit (bayHeight d%60) (e%4) t i
      (jsnTop d (bayWidth d) (bayHeight d) i) (jsnBottom q m i)=false := by
  by_contra! nope
  have hit : yulHit (bayHeight d%60) (e%4) t i
      (jsnTop d (bayWidth d) (bayHeight d) i) (jsnBottom q m i)=true := by simpa using nope
  simp only [yulHit,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hit
  rcases hit with ⟨rfl,head⟩|⟨⟨rfl,dv⟩,ok⟩
  · exact mlv_bound bad H (by omega) deep head
  have bot : jsnBottom q m (t+10)=2^11*(jsnBottom q m (t+10)/2048) := by
    change jsnBottom q m (t+10)=2048*(jsnBottom q m (t+10)/2048)
    omega
  rcases ok with lst|⟨⟨⟨hn,ht⟩,hw⟩,hl⟩
  · exact nem_no bad H (by omega) deep bot (yul_clear lst)
  exact yul_exception bad H ht hw hl deep bot hn

theorem yul_gap (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 27≤t) :
    30≤t := by
  by_contra! small
  obtain ⟨lo,hi,_⟩ := yus_seed H
  let i := jsnTop d (bayWidth d) (bayHeight d) 2-4
  have il : i<4 := by unfold i;omega
  have eq : 4+i=jsnTop d (bayWidth d) (bayHeight d) 2 := by unfold i;omega
  have path := yul_tree bad H rfl (yul_avoid bad H tp) tp
    (le_refl 2) (by omega) 26 (by omega)
  have check := yul_table bad H
  rw [yulAll,List.all_eq_true] at check
  have hit := check i (List.mem_range.mpr il)
  rw [eq,path] at hit
  contradiction

open FiveNoFive FiveSuccessorCatalog

theorem yul_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    let δ := 2*padicValNat 2 n-(4*bayHeight d+2*bayWidth d)
    let t := δ/2+3
    let k := wlwDepth t (padicValNat 2 n)
    let a := t/2
    54≤δ ∧ (2^k+1)*2^(bayWidth d-bayHeight d)≤2^k*(2^bayWidth d-d) ∧
    2^a*(2^bayWidth d-d)<(2^(a+1)-1)*2^(bayWidth d-bayHeight d) := by
  intro δ t k a
  have old := xct_width D free bad upper
  refine ⟨?_,old.2⟩
  obtain ⟨m,T,f,x,q,H⟩ := endive_data D free bad upper
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  unfold elmDistance at sc off
  have gap : 48≤δ := old.1
  have eq : t=T := by unfold t δ;omega
  have later := yul_gap fail H (by unfold t at eq;omega)
  unfold t at eq
  omega

theorem yul_distance {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    4*bayHeight d+2*bayWidth d+54≤2*padicValNat 2 n := by
  have gap := (yul_width D free bad upper).1
  omega

#print axioms yul_avoid
#print axioms yul_gap
#print axioms yul_width
#print axioms yul_distance

end FiveSeedForest
