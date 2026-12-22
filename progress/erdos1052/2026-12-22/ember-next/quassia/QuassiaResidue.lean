import QuassiaWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem qa_mod (fixed : 1260∣h-1) (dyadic : 2^b∣h-1)
    (grade : g+4*h=e+4) (high : 1≤h) (cap : g<1260*2^b) :
    e%(1260*2^b)=g := by
  have odd : 315∣h-1 := dvd_trans (by decide : 315∣1260) fixed
  have cop := (Nat.coprime_two_right.mpr (by decide : Odd 315)).pow_right b
  have both := cop.mul_dvd_of_dvd_of_dvd odd dyadic
  have div : 1260*2^b∣e-g := by
    rw [show e-g=4*(h-1) by omega,show 1260*2^b=4*(315*2^b) by ring]
    exact mul_dvd_mul_left _ both
  have eq := ((Nat.modEq_iff_dvd' (by omega : g≤e)).mpr div).symm
  unfold Nat.ModEq at eq
  exact eq.trans (Nat.mod_eq_of_lt cap)

theorem qa_residue (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (gap : g=e+4-4*bayHeight d) (slack : hbSlack e u g≤B*u)
    (limit : B^6≤e) (log : s=Nat.log 2 e) (large : 128≤s)
    (length : a=qaLength s) (exp : b=Nat.log 2 (a+2)) :
    s/4≤a ∧ a+4≤g ∧ g≤s-12 ∧ e%(1260*2^b)=g ∧
      OrPath d (bayWidth d) (bayHeight d) a := by
  have cost := qa_window bad dist gap slack limit log large
  rw [←length] at cost
  obtain ⟨low,top,fit,path⟩ := qa_cut bad dist gap cost
  rw [←log] at top
  have m := (qa_scale large).1
  rw [←length] at m
  have thin : ngRoom e u g≤5*e := by
    have := (Nat.le_mul_of_pos_left _ (by positivity : 0<2^(a+1))).trans cost
    omega
  obtain ⟨_,_,phase,high,_,grade⟩ := pl_facts bad dist gap thin
  have fixed := pl_fixed path high phase (by omega)
  have dyadic := or_growing (b:=b) path (by omega) fit
    (by rw [exp];exact Nat.pow_log_le_self 2 (by omega))
  have above := Nat.lt_pow_succ_log_self (by decide : 1<2) (a+2)
  rw [←exp,pow_succ] at above
  exact ⟨m,low,top,qa_mod fixed dyadic grade (by omega) (by omega),path⟩

theorem qa_unique (one : PoppyBad e d) (two : PoppyBad e f)
    (first : hbSlack e (elmDistance e (2*bayWidth d)) (e+4-4*bayHeight d)≤B*elmDistance e (2*bayWidth d))
    (second : hbSlack e (elmDistance e (2*bayWidth f)) (e+4-4*bayHeight f)≤C*elmDistance e (2*bayWidth f))
    (bl : B^6≤e) (cl : C^6≤e) (high : 128≤Nat.log 2 e) :
    bayHeight d=bayHeight f := by
  obtain ⟨_,low,_,x,_⟩ := qa_residue one rfl rfl first bl rfl high rfl rfl
  obtain ⟨_,_,_,y,_⟩ := qa_residue two rfl rfl second cl rfl high rfl rfl
  have := x.symm.trans y
  omega

#print axioms qa_mod
#print axioms qa_residue
#print axioms qa_unique

end FiveSeedForest
