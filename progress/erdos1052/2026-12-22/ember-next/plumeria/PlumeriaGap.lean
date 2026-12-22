import PlumeriaPrimes

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem pl_large (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (gap : g=e+4-4*bayHeight d) (thin : ngRoom e u g≤5*e) : 2*g<u := by
  obtain ⟨gp,_,_,_⟩ := hb_data bad dist gap
  obtain ⟨_,_,big,close,_⟩ := quill_facts bad
  rw [←dist] at close
  by_contra! small
  unfold ngRoom at thin
  have c : 6*e<(3*e+u)*g-2*u^2+12*u := by
    have s : 3*e-3*u+3*u=3*e := Nat.sub_add_cancel (by omega)
    have mult := congrArg (· *g) s
    have ub : 6*e+2*u^2<(3*e+u)*g+12*u := by
      nlinarith only [Nat.mul_le_mul_right u small,Nat.mul_le_mul_left (3*e-3*u) gp,
        mult,s,close,big]
    omega
  omega

theorem pl_facts (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (gap : g=e+4-4*bayHeight d) (thin : ngRoom e u g≤5*e) :
    2*g<u ∧ e%6=1 ∧ bayHeight d%4=1 ∧ 5≤bayHeight d ∧
      21≤bayWidth d-bayHeight d ∧ g+4*bayHeight d=e+4 := by
  have large := pl_large bad dist gap thin
  obtain ⟨close,k,q,H,_⟩ := mu_data bad dist gap large
  have high := H.lower.high
  have sp := H.lower.split
  have grade := H.grade
  have big := (quill_facts bad).2.2.1
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have res := D.residue
  have phase := jasmine_height D free fail
  exact ⟨large,res,phase,by omega,by omega,grade⟩

theorem pl_short (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (gap : g=e+4-4*bayHeight d) (thin : 32*ngRoom e u g≤5*e) :
    bayHeight d%12=1 ∧ g%6=1 := by
  obtain ⟨large,res,phase,high,fit,grade⟩ := pl_facts bad dist gap (by omega)
  have path := or_path (a:=4) bad dist gap large (by omega) thin
  have fixed := pl_13 path high phase le_rfl
  exact ⟨fixed,by omega⟩

theorem pl_three (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (gap : g=e+4-4*bayHeight d) (off : g%6≠1) :
    64*u^2+5*e<32*((3*e+u)*g+12*u) := by
  have gt : 5*e<32*ngRoom e u g := by
    by_contra! thin
    exact off (pl_short bad dist gap thin).2
  have low := (hb_data bad dist gap).2.2.2.1
  unfold hbSlack at low
  rw [show (3*e+2*u)*g=(3*e+u)*g+u*g by ring] at low
  unfold ngRoom at gt
  omega

#print axioms pl_large
#print axioms pl_facts
#print axioms pl_short
#print axioms pl_three

end FiveSeedForest
