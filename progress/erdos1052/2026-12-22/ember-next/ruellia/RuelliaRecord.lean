import RuelliaData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rll_point (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (floor : t/2≤a) (cap : a≤t-1) (zero : pavC d a=0) (sz : k=2*a+2+i) (deep : k≤m) :
    (2*pavC d (a+i)+rllBit (pavC d (a+i)))^2<4*2^i*(rllS d q m k+2) ∧
    2^i*rllS d q m k<(pavC d (a+i)+1)^2 ∧
    (k=m → 2^i*(rllS d q m k+1)<(pavC d (a+i)+1)^2) := by
  have line := (rll_line bad H tp floor cap zero (by omega) deep).1
  obtain ⟨sm,lg,fin⟩ := rll_sq bad H (by omega) deep line
  obtain ⟨lo,hi⟩ := rll_floor bad H (by omega : 2≤a+i) (by omega : a+i+(a+2)=k) deep
  exact rll_scale sz lo hi sm lg fin

theorem rll_data (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (floor : t/2≤a) (cap : a≤t-1) (zero : pavC d a=0) (nz : pavC d (a+1)≠0)
    (len : 2*a+2+l=m) :
    Rll (fun i => pavC d (a+i)) (fun i => rllS d q m (2*a+2+i)) l := by
  have room := qis_room bad H tp floor cap zero
  constructor
  · obtain ⟨b,bb,eq⟩ := pav_child bad H (by omega : a+1≤m)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at bb
    omega
  · intro i ii
    obtain ⟨b,bb,eq⟩ := pav_child bad H (by omega : a+i+1≤m)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at bb
    rw [←Nat.add_assoc a i 1,←Nat.add_assoc (2*a+2) i 1]
    exact ⟨by omega,rll_grow bad H tp floor cap zero (by omega) (by omega)⟩
  · intro i ii
    exact pav_digit bad H (by omega : 2≤a+i) (by omega)
  · intro i ii
    have deep : 2*a+2+i≤m := by omega
    obtain ⟨line,md⟩ := rll_line bad H tp floor cap zero (by omega) deep
    have dy : endiveDigit (pavY d m (2*a+2+i)%15)=true := endive_digit H.band.legal _
    exact rll_sum (pav_digit bad H (by omega) deep) dy (by omega)
  · intro i ii
    exact (rll_point (i:=i) bad H tp floor cap zero rfl (by omega)).1
  · intro i ii
    exact (rll_point (i:=i) bad H tp floor cap zero rfl (by omega)).2.1
  · refine ⟨(rll_point (i:=l) bad H tp floor cap zero rfl len.le).2.2 len,?_⟩
    rw [len]
    obtain ⟨line,md⟩ := rll_line bad H tp floor cap zero (by omega : t≤m) le_rfl
    rw [pavY,Nat.sub_self,pow_zero,Nat.div_one] at md
    have y0 := nerine_fifteen H.band.legal
    rw [show rllS d q m m%15=pavC d m%15 by omega]
    exact pav_digit bad H (by omega) le_rfl

#print axioms rll_point
#print axioms rll_data

end FiveSeedForest
