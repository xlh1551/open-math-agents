import PavoniaRound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem pav_mod3 (dig : endiveDigit (z%15)=true) : z%3=0 ∨ z%3=1 := by
  simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at dig
  omega

theorem pav_even (d1 : endiveDigit (z%15)=true) (d2 : endiveDigit (2*z%15)=true) :
    z%15=0 := by
  simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at d1 d2
  omega

theorem pav_force (next : N+C+1=2^(k+1) ∨ N+C+1=2^(k+1)+1)
    (cb : C=2*c ∨ C=2*c+1) (y0 : Y+2*n=2*y+N)
    (nb : N=2*n ∨ N=2*n+1)
    (cd : endiveDigit (c%15)=true) (yd : endiveDigit (y%15)=true)
    (cd' : endiveDigit (C%15)=true) (yd' : endiveDigit (Y%15)=true)
    (base : y+(2^w+1) ≡ 2^(k+1)+n [MOD 15]) (ew : w=1 ∨ w=3) :
    N+C=2^(k+1) := by
  have third := base.of_dvd (by decide : 3∣15)
  unfold Nat.ModEq at third
  have wc : 2^w=2 ∨ 2^w=8 := by rcases ew with rfl|rfl <;> decide
  have yc := pav_mod3 yd
  have cc := pav_mod3 cd
  have yc' := pav_mod3 yd'
  have cc' := pav_mod3 cd'
  rw [pow_succ] at next third ⊢
  omega

theorem pav_line (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (floor : t/2≤a) (cap : a≤t-1) (zero : pavC d a=0) :
    jsnBottom q m t+pavC d t=2^t := by
  have off := H.offset
  have ou := H.ou
  have mt : t≤m := by omega
  have ew : e%4=1 ∨ e%4=3 := by
    have res : e%6=1 := by
      obtain ⟨n,S,D,_,rfl,_⟩ := bad
      exact D.residue
    omega
  let k := t-1
  have eq : k+1=t := by unfold k;omega
  have next := pav_pair bad H zero (by omega : 2≤k+1) (by omega) (by omega) (by omega)
  obtain ⟨b,bb,nb,yb⟩ := pav_copy H eq.ge (eq.le.trans mt)
  obtain ⟨i,ii,ci⟩ := pav_child bad H (eq.le.trans mt)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ii bb
  have base : pavY d m k+(2^(e%4)+1) ≡ 2^(k+1)+jsnBottom q m k [MOD 15] := by
    have md := cms_low H (rfl : e%4=e%4)
    unfold pavY jsnBottom
    rw [show m-k=u by omega,eq]
    unfold endiveDiff at md
    unfold Nat.ModEq
    rw [Nat.add_mod ((d-1)/2^u) (2^(e%4)+1)]
    omega
  rw [←eq]
  exact pav_force (c:=pavC d k) next (by omega) (show pavY d m (k+1)+2*jsnBottom q m k =
      2*pavY d m k+jsnBottom q m (k+1) by omega)
    (by omega) (pav_digit bad H (by omega) (by omega))
    (endive_digit H.band.legal (m-k)) (pav_digit bad H (by omega) (by omega))
    (endive_digit H.band.legal (m-(k+1))) base ew

theorem pav_turn (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (floor : t/2≤a) (cap : a≤t-1) (zero : pavC d a=0) :
    ∃ k, t≤k ∧ k≤t+1 ∧ k≤m ∧ 0<pavC d k ∧ pavC d k%2=0 := by
  have off := H.offset
  have ou := H.ou
  have mt : t≤m := by omega
  have line := pav_line bad H tp floor cap zero
  have lt := pav_bound H mt
  have pos : 0<pavC d t := by omega
  by_cases even : pavC d t%2=0
  · exact ⟨t,le_rfl,by omega,mt,pos,even⟩
  have deep : t+1≤m := by
    by_contra! stop
    have qp := H.main.oq
    have pow : 2∣2^t := dvd_pow_self 2 (by omega : t≠0)
    rw [jsnBottom,show m-t=0 by omega,pow_zero,Nat.div_one] at line
    omega
  have next := pav_pair bad H zero (by omega : 2≤t+1) (by omega) (by omega) deep
  rw [pow_succ] at next
  obtain ⟨b,bb,nb,_⟩ := pav_copy H (by omega) deep
  obtain ⟨i,ii,ci⟩ := pav_child bad H deep
  refine ⟨t+1,by omega,le_rfl,deep,by omega,by omega⟩

theorem pav_double (d1 : endiveDigit (z%15)=true) (d2 : endiveDigit (Z%15)=true)
    (eq : Z=2*z) : z%15=0 ∧ Z%15=0 := by
  subst Z
  have h := pav_even d1 d2
  exact ⟨h,by omega⟩

theorem pav_phases (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (floor : t/2≤a) (cap : a≤t-1) (zero : pavC d a=0) :
    u%4=1 ∧ ((t%4=1 ∧ e%4=1) ∨ (t%4=0 ∧ e%4=3)) := by
  have off := H.offset
  have ou := H.ou
  have mt : t≤m := by omega
  have line := pav_line bad H tp floor cap zero
  have dc := pav_digit bad H (by omega) mt
  have dy : endiveDigit (pavY d m t%15)=true := endive_digit H.band.legal _
  have both : pavC d t%15=0 ∧ pavY d m t%15=0 := by
    by_cases more : t+1≤m
    · have nx := pav_pair bad H zero (by omega : 2≤t+1) (by omega) (by omega) more
      rw [pow_succ] at nx
      obtain ⟨b,_,nb,yb⟩ := pav_copy H (by omega) more
      obtain ⟨i,_,ci⟩ := pav_child bad H more
      have ny : endiveDigit (pavY d m (t+1)%15)=true := endive_digit H.band.legal _
      exact ⟨(pav_double dc (pav_digit bad H (by omega) more) (by omega)).1,
        (pav_double dy ny (by omega)).1⟩
    have qp := H.main.oq
    have pow : 2∣2^t := dvd_pow_self 2 (by omega : t≠0)
    rw [jsnBottom,show m-t=0 by omega,pow_zero,Nat.div_one] at line
    have st : t-1+1=t := by omega
    obtain ⟨i,ii,ci⟩ := pav_child bad H (st.le.trans mt)
    rw [st] at ci
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ii
    refine ⟨(pav_double (pav_digit bad H (by omega : 2≤t-1) (by omega)) dc (by omega)).2,?_⟩
    rw [pavY,show m-t=0 by omega,pow_zero,Nat.div_one]
    exact nerine_fifteen H.band.legal
  have y0 := cms_low H (rfl : e%4=e%4)
  have sh := nerine_shift H.main (show bayWidth d-x=m-t+1 by have := H.ux;omega)
  have old := cms_shift H
  have tr := nerine_cycle t
  have ew : e%4=1 ∨ e%4=3 := by
    have res : e%6=1 := by
      obtain ⟨n,S,D,_,rfl,_⟩ := bad
      exact D.residue
    omega
  have md : (3*2^t)%15=(2*(2^(e%4)+1))%15 := by
    unfold endiveDiff at y0
    rw [Nat.add_mod (2^t) ((q-1)/2^u)] at y0
    rw [pow_one] at sh
    unfold jsnBottom at line
    unfold pavY at both
    omega
  rw [Nat.mul_mod, tr, ←Nat.mul_mod] at md
  have sc := H.scale
  have gr := H.grade
  have tt : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
  rcases tt with h|h|h|h <;> rcases ew with r|r <;> rw [h,r] at md <;> omega

#print axioms pav_mod3
#print axioms pav_even
#print axioms pav_force
#print axioms pav_line
#print axioms pav_turn
#print axioms pav_double
#print axioms pav_phases

end FiveSeedForest
