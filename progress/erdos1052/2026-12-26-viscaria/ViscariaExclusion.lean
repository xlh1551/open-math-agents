import ViscariaPrefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem vsc_start (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (tr : t%4=2) (er : e%4=3)
    (head : jsnTop d (bayWidth d) (bayHeight d) a=2^a)
    (lo : t/2≤a) (hi : a≤t-1) (le : s≤t-2)
    (start : 2≤k) (phase : k%4=0) (ka : k≤a) (len : k+w=t-1) :
    vscTree s w 0 0=true := by
  have mt : t≤m := by have := H.offset;have := H.ou;omega
  have fit := (nym_data bad H).2.1
  have top := mlv_cut head (by omega) ka
  have line := (spn_start bad H head tp lo hi).1
  have sum := pav_sum bad H (show k≤m by omega)
  rw [top,pow_succ'] at sum
  have cy := nerine_cycle k
  rw [phase,pow_zero] at cy
  have md : 0%15=pavC d k%15 := by omega
  exact vsc_path (s:=s) (w:=w) (k:=k) (c:=0) (r:=0)
    bad H tp tr er line le start len top md

theorem vsc_exclude (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (tr : t%4=2) (er : e%4=3) :
    jsnTop d (bayWidth d) (bayHeight d) (max (t-18) (t/2))≠2^(max (t-18) (t/2)) := by
  intro head
  have path := vsc_start (k:=t-18) (s:=22) (w:=17) bad H tp tr er head
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact Bool.noConfusion (path.symm.trans vsc_table)

#print axioms vsc_start
#print axioms vsc_exclude

end FiveSeedForest
