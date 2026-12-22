import RoseSides

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rose_range (big : 1<d) (dv : d∣2^e+1) (proper : d<2^e+1)
    (hp : 1≤h) (near : elmDistance d (2^j)*2^h≤2^j) :
    3≤e ∧ 0<j ∧ j<e := by
  have ep : 0<e := by by_contra! no;rw [show e=0 by omega,pow_zero] at proper;omega
  obtain ⟨f,df⟩ := dv
  have other : 1<f := by
    rw [df] at proper
    exact lt_of_not_ge (fun h => proper.not_ge ((Nat.mul_le_mul_left _ h).trans (mul_one _).le))
  have dl := ((rose_parity df.symm ep).resolve_right (by omega)).2
  have fl := ((rose_parity ((mul_comm f d).trans df.symm) ep).resolve_right (by omega)).2
  have ee : 3≤e := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    have := Nat.mul_le_mul dl fl
    omega
  have half := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) hp)).trans near
  have jd := Nat.mul_le_mul_left d fl
  have jp : 0<j := by
    by_contra! no
    rw [show j=0 by omega,pow_zero] at half
    unfold elmDistance at half
    omega
  refine ⟨ee,jp,(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ?_⟩
  unfold elmDistance at half
  omega

theorem rose_geometric (big : 1<d) (dv : d∣2^e+1) (proper : d<2^e+1)
    (hp : 1≤h) (near : elmDistance d (2^j)*2^h≤2^j) :
    (2*h-1)^2<j*(e-j) ∨ RoseException e d j h := by
  obtain ⟨ee,jp,je⟩ := rose_range big dv proper hp near
  by_cases high : 2≤h
  · obtain ⟨f,df⟩ := dv
    have other : 1<f := by
      rw [df] at proper
      exact lt_of_not_ge (fun h => proper.not_ge ((Nat.mul_le_mul_left _ h).trans (mul_one _).le))
    rcases lt_trichotomy e (2*j) with up|half|down
    · rw [mul_comm j]
      exact rose_upper df.symm (by omega) (by omega) big other high near
    · left
      rw [show e-j=j by omega]
      exact rose_middle df.symm half big high near
    exact rose_lower ((mul_comm _ _).trans df.symm) (by omega) (by omega) big high near
  left
  rw [show h=1 by omega]
  by_cases one : j=1
  · rw [one,one_mul];omega
  exact lt_of_lt_of_le (by omega : (2*1-1)^2<j) (Nat.le_mul_of_pos_right _ (by omega))

theorem rose_from_geometry (jp : j≤e) (hp : 1≤h)
    (bd : (2*h-1)^2<j*(e-j)) : elmDistance e (2*j)^2+8*e*h<2*e*(e+2) := by
  have norm : elmDistance e (2*j)^2+4*(2*h-1)^2<e^2 := by
    have t := yew_square e (2*j)
    have eq := congrArg (fun i : ℕ => j*i) (Nat.sub_add_cancel jp)
    nlinarith only [t,eq,bd]
  have link : 2*(2*h-1)+2=4*h := by omega
  have cmp := congrArg (fun i : ℕ => 2*e*i) link
  have sq : 4*e*(2*h-1)≤e^2+4*(2*h-1)^2 := by
    nlinarith only [yew_square e (2*(2*h-1)),Nat.zero_le (elmDistance e (2*(2*h-1))^2)]
  nlinarith only [norm,cmp,sq]

#print axioms rose_range
#print axioms rose_geometric
#print axioms rose_from_geometry

end FiveSeedForest
