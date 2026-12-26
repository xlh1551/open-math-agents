import WisteriopsisPath

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem wlw_residue (hd : endiveDigit (C%15)=true)
    (zd : z%15=0 ∨ z%15=1 ∨ z%15=3 ∨ z%15=7)
    (cc : (C+(r+1))%15=2) (zc : z%15=(r+6)%15) :
    r%15 ∈ [1,9] := by
  simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem wlw_start (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (tr : t%4=2) (er : e%4=3)
    (head : jsnTop d (bayWidth d) (bayHeight d) a=2^a)
    (low : jsnTop d (bayWidth d) (bayHeight d) k=2^k)
    (ah : t/2≤a) (cap : a≤t-1) (kt : k+w=t-1) (kp : 2≤k)
    (ws : w≤s) (st : s≤t-2) :
    ∃ r, jsnTop d (bayWidth d) (bayHeight d) (t-1)=2^(t-1)+r ∧
      (wlwTable w s=true ∨ (w=29 ∧ r ∈ [281155584,281156641,504367104,504368161])) := by
  have mt : t≤m := by have := H.offset;have := H.ou;omega
  have fit := (nym_data bad H).2.1
  obtain ⟨r,top,hi⟩ := spn_above (k:=t-1) (a:=k)
    (D:=2^bayWidth d-d) (l:=bayWidth d-bayHeight d) low (by omega) (by omega)
  change jsnTop d (bayWidth d) (bayHeight d) (t-1)=2^(t-1)+r at top
  rw [show t-1-k=w by omega] at hi
  refine ⟨r,top,?_⟩
  by_cases exc : wlwExcept w r
  · exact Or.inr exc
  left
  have line := (spn_start bad H head tp ah cap).1
  have lo := (vsc_leaf (s:=0) bad H tp tr er line (by omega) top).1
  have val := pav_sum bad H (show t-1≤m by omega)
  rw [top,pow_succ' 2 (t-1)] at val
  have sum : pavC d (t-1)+(r+1)=2^(t-1) := by omega
  have two : 2^(t-1)=2*2^(t-2) := by rw [←pow_succ',show t-2+1=t-1 by omega]
  have bot : jsnBottom q m t=2^(t-2)+r := by omega
  have sh := spn_shift H tp
  rw [er,show (2:ℕ)^3=8 by decide,bot] at sh
  have cm := nerine_cycle (t-2)
  rw [show (t-2)%4=0 by omega,pow_zero] at cm
  have md : pavY d m t%15=(r+6)%15 := by omega
  have hd := pav_digit bad H (k:=t-1) (by omega) (by omega)
  have key := wlw_residue (z:=pavY d m t) (r:=r) hd (nerine_prefix H.band.legal (m-t)) (by omega) md
  have jp : 0<wlwGroup w := by unfold wlwGroup;split <;> decide
  refine List.any_eq_true.mpr ⟨r%15,key,List.any_eq_true.mpr
    ⟨r%2^24%wlwGroup w,List.mem_range.mpr (Nat.mod_lt _ jp),?_⟩⟩
  have path := wlw_path (w:=w) (i:=0) (s:=s) bad H tp tr bot md sum (by omega)
    lo hi exc (by omega) (by omega)
  simpa only [pow_zero,Nat.mod_one] using path

#print axioms wlw_residue
#print axioms wlw_start

end FiveSeedForest
