import ViscariaWalk

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem vsc_leaf (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (tr : t%4=2) (er : e%4=3)
    (line : jsnBottom q m t+pavC d (t-1)+1=3*2^(t-2)) (le : s≤t-2)
    (top : jsnTop d (bayWidth d) (bayHeight d) (t-1)=2^(t-1)+r) :
    2≤r ∧ vscWalk r s 0 0 0=true := by
  have mt : t≤m := by have := H.offset;have := H.ou;omega
  have fit := (nym_data bad H).2.1
  have sum := pav_sum bad H (show t-1≤m by omega)
  rw [top,pow_succ' 2 (t-1)] at sum
  have two : 2^(t-1)=2*2^(t-2) := by rw [←pow_succ',show t-2+1=t-1 by omega]
  have bot : jsnBottom q m t=2^(t-2)+r := by omega
  have lo : 2≤r := by
    by_contra! low
    obtain ⟨b,bb,bit⟩ := jsn_child (y:=2^bayWidth d-d)
      (show t-2+1≤bayWidth d-bayHeight d by omega)
    change jsnTop d (bayWidth d) (bayHeight d) (t-2+1)=
      2*jsnTop d (bayWidth d) (bayHeight d) (t-2)+b at bit
    rw [show t-2+1=t-1 by omega,top] at bit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at bb
    exact umb_exclude bad H tp tr er (by omega)
  have sh := spn_shift H tp
  rw [er,show (2:ℕ)^3=8 by decide,bot] at sh
  have cm := nerine_cycle (t-2)
  rw [show (t-2)%4=0 by omega,pow_zero] at cm
  have md : pavY d m t%15=(r+6)%15 := by omega
  have path := vsc_reach (i:=0) (s:=s) H tp bot md (by omega)
  simp only [pow_zero,Nat.mod_one] at path
  exact ⟨lo,path⟩

theorem vsc_path (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (tr : t%4=2) (er : e%4=3)
    (line : jsnBottom q m t+pavC d (t-1)+1=3*2^(t-2)) (le : s≤t-2)
    (start : 2≤k) (len : k+w=t-1)
    (top : jsnTop d (bayWidth d) (bayHeight d) k=2^k+r) (md : c%15=pavC d k%15) :
    vscTree s w c r=true := by
  have mt : t≤m := by have := H.offset;have := H.ou;omega
  induction w generalizing k c r with
  | zero =>
    have ke : k=t-1 := by omega
    subst k
    obtain ⟨lo,path⟩ := vsc_leaf bad H tp tr er line le top
    have dg := pav_digit bad H start (by omega)
    simp only [vscTree,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨by rw [md,dg],lo⟩,path⟩
  | succ w ih =>
    have deep : k+1≤m := by omega
    have dg := pav_digit bad H start (by omega)
    rw [vscTree,Bool.and_eq_true]
    refine ⟨by rw [md,dg],?_⟩
    obtain ⟨b,hb,bit⟩ := jsn_child (y:=2^bayWidth d-d) (deep.trans (nym_data bad H).2.1)
    change jsnTop d (bayWidth d) (bayHeight d) (k+1)=
      2*jsnTop d (bayWidth d) (bayHeight d) k+b at bit
    have now := pav_sum bad H (show k≤m by omega)
    have next := pav_sum bad H deep
    rw [pow_succ' 2 (k+1),bit] at next
    refine List.any_eq_true.mpr ⟨b,hb,ih (k:=k+1) (c:=2*c+1-b) (r:=2*r+b)
      (by omega) (by omega) ?_ ?_⟩
    · rw [bit,top,pow_succ']
      omega
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    omega

#print axioms vsc_leaf
#print axioms vsc_path

end FiveSeedForest
