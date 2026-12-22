import QuassiaScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem qa_window (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (gap : g=e+4-4*bayHeight d) (slack : hbSlack e u g≤B*u)
    (limit : B^6≤e) (log : s=Nat.log 2 e) (large : 128≤s) :
    2^(qaLength s+1)*ngRoom e u g≤e := by
  obtain ⟨gp,cap,up,low,sq,_⟩ := hb_data bad dist gap
  rw [←log] at cap
  have ep := (quill_facts bad).2.2.1
  have lower : 2^s≤e := by rw [log];exact Nat.pow_log_le_self _ (by omega)
  have gb : g<B := Nat.lt_of_mul_lt_mul_left (show u*g<u*B by
    rw [mul_comm u B];exact low.trans_le slack)
  have cost : ngRoom e u g≤4*B*u := by
    unfold ngRoom
    have hd : (3*e+u)*g-2*u^2≤hbSlack e u g :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right g (by omega)) _
    have h : B+12≤4*B := by omega
    have bd := Nat.mul_le_mul_right u h
    rw [add_mul] at bd
    omega
  exact qa_six cost limit (sq.trans (Nat.mul_le_mul_left _ (by omega : g≤s)))
    (qa_budget (qa_scale large).2 lower)

theorem qa_floor (auto : 5*e<(2^g-1)*E) (cost : 2^(a+1)*E≤e) :
    a+4≤g := by
  by_contra! small
  have cap : 2^g≤4*2^(a+1) := by
    rw [show (4:ℕ)=2^2 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have t := Nat.mul_le_mul_right E ((Nat.sub_le (2^g) 1).trans cap)
  rw [mul_assoc 4] at t
  omega

theorem qa_cut (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (gap : g=e+4-4*bayHeight d) (cost : 2^(a+1)*ngRoom e u g≤e) :
    a+4≤g ∧ g≤Nat.log 2 e-12 ∧ a+2≤bayHeight d ∧
      OrPath d (bayWidth d) (bayHeight d) a := by
  have thin : ngRoom e u g≤5*e := by
    have := (Nat.le_mul_of_pos_left _ (by positivity : 0<2^(a+1))).trans cost
    omega
  obtain ⟨large,_,_,_,_,grade⟩ := pl_facts bad dist gap thin
  obtain ⟨auto,k,q,H,_⟩ := ng_data bad dist gap large
  have low := qa_floor auto cost
  have top := (hb_data bad dist gap).2.1
  have big := (quill_facts bad).2.2.1
  have grow := (nerine_growth (e:=e) (by omega)).2
  have sp := H.lower.split
  have near := (mu_data bad dist gap large).1
  exact ⟨low,top,by omega,or_path bad dist gap large (by omega) (by omega)⟩

#print axioms qa_window
#print axioms qa_floor
#print axioms qa_cut

end FiveSeedForest
