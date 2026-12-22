import QuillWord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

attribute [local irreducible] quillAll

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem quill_build (H : KalmiaSide e d j h u q C) (large : 65536≤e)
    (odd : Odd e) (path : WattlePath d) (edt : QuillPath d) (eight : d%8=1)
    (near : (2^j-d)*2^h≤2*2^j) (ht : 4*h≤e+1)
    (gap : e+4-4*h+12≤Nat.log 2 e)
    (width : 104*u<e) (distance : u=elmDistance e (2*j)) :
    ∃ b m z x : ℕ, b<2 ∧ z∈quillSamples m ∧ 2*m=u+(e+4-4*h) ∧
      PoppyRecord e d b (Nat.log 2 e) m z h u q x := by
  have grow := (nerine_growth (show 361≤e by omega)).2
  have oe := Nat.odd_iff.mp odd
  unfold elmDistance at distance
  have ou : u%2=1 := by omega
  let k := (e+u)/2-2*h
  have sc : 2*k+4*h=e+u := by unfold k;omega
  have lim := nerine_limit H sc (show k≤u+Nat.log 2 e+4 by omega)
  have band := (lantana_frame (r:=7) (s:=u+Nat.log 2 e+11) H sc (wattle_ivy path) eight near
    (by omega) (by omega) (by omega) lim le_rfl).1
  have oq : q%2=1 := by
    have h8 := kalmia_eight H odd (by omega) eight
    have dv : 2∣2^u := pow_dvd_pow 2 (show 1≤u by omega)
    unfold Nat.ModEq at h8
    omega
  obtain ⟨x,low,eq,ox,link⟩ := poppy_root H (show 2*((e+u)/2)=e+u by omega)
  have ma : k+2≤j-h := by omega
  obtain ⟨z,hz,word⟩ := quill_word band edt ma le_rfl
  obtain ⟨l,r⟩ := orchid_scale band ma
  let s := Nat.log 2 e
  refine ⟨if 2*e<3*2^s then 0 else 1,k+2,z,x,by split <;> decide,hz,by omega,?_⟩
  refine ⟨Nat.pow_log_le_self 2 (by omega),Nat.lt_pow_succ_log_self (by decide) _,rfl,
    ht,by omega,by omega,ou,by omega,oq,(lantana_bound band).2,by omega,
    ⟨_,word,l,r⟩,?_,eq,link⟩
  intro v small
  apply le_trans _ low
  rw [←pow_mul,←pow_succ',←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms quill_build

end FiveSeedForest
