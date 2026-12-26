import SaponariaPair

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem spn_ceven (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (start : 3≤k)
    (deep : k≤m) (ev : pavC d k%2=0) : pavC d k%15=0 := by
  have suc : k-1+1=k := by omega
  obtain ⟨b,bb,bit⟩ := pav_child bad H (suc.le.trans deep)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bb
  rw [suc] at bit
  exact (pav_double (pav_digit bad H (by omega : 2≤k-1) (by omega))
    (pav_digit bad H (by omega) deep) (by omega)).2

theorem spn_yeven (H : EndiveRecord e d j h u g m t f x q)
    (tp : 1≤t) (low : t≤k) (deep : k≤m) (ev : jsnBottom q m k%2=0) :
    pavY d m k%15=0 := by
  have suc : k-1+1=k := by omega
  obtain ⟨b,bb,nb,yb⟩ := pav_copy H (low.trans suc.ge) (suc.le.trans deep)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bb
  rw [suc] at nb yb
  have yp : endiveDigit (pavY d m (k-1)%15)=true := endive_digit H.band.legal _
  have yc : endiveDigit (pavY d m k%15)=true := endive_digit H.band.legal _
  exact (pav_double yp yc (by omega)).2

theorem spn_double (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (head : jsnTop d (bayWidth d) (bayHeight d) a=2^a)
    (tp : 25≤t) (low : t≤k) (ak : a≤k-1) (deep : k≤m) (narrow : k<2*a+2 ∨ k=m)
    (one : jsnBottom q m k+pavC d (k-1)=3*2^(k-2)) :
    pavC d (k-1)%15=0 ∧ pavY d m k%15=0 := by
  by_cases more : k+1≤m
  · have nx := spn_pair bad H head (by omega : 2≤k+1) (by omega) (by omega) more
    rw [show k+1-1=k by omega,show k+1-2=k-2+1 by omega,pow_succ] at nx
    obtain ⟨b,_,nb,yb⟩ := pav_copy H (by omega) more
    have suc : k-1+1=k := by omega
    obtain ⟨i,_,ci⟩ := pav_child bad H (suc.le.trans deep)
    rw [suc] at ci
    have yp : endiveDigit (pavY d m k%15)=true := endive_digit H.band.legal _
    have yc : endiveDigit (pavY d m (k+1)%15)=true := endive_digit H.band.legal _
    exact ⟨(pav_double (pav_digit bad H (by omega : 2≤k-1) (by omega))
      (pav_digit bad H (by omega) deep) (by omega)).1,(pav_double yp yc (by omega)).1⟩
  have pow : 2∣2^(k-2) := dvd_pow_self 2 (by omega : k-2≠0)
  have qp := H.main.oq
  have ev : jsnBottom q m k%2=0 := by
    rw [jsnBottom,show m-k=0 by omega,pow_zero,Nat.div_one];omega
  exact ⟨spn_ceven bad H (by omega) (by omega) (by omega),spn_yeven H (by omega) low deep ev⟩

#print axioms spn_ceven
#print axioms spn_yeven
#print axioms spn_double

end FiveSeedForest
