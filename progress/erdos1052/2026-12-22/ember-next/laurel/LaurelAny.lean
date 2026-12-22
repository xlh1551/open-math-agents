import LaurelBand
import AspenOrbit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem laurel_witness (high : 100*M<e) (scale : 2*L+2≤M)
    (_big : 1<d) (dv : d∣2^e+1) (proper : d<2^e+1) (upper : e<2*c)
    (fail : elmDistance d (2^c)^2≤L*2^c) :
    ∃f a q : ℕ,1<f ∧ d*f=2^e+1 ∧ e=a+c ∧ a<c ∧
      d+2^(c-a)*f=2*2^c+q ∧ 2^(c-a)*elmDistance f (2^a)^2+1=f*q ∧ q≤2*L+2 := by
  have large : 4*L<2^c := by have := Nat.lt_two_pow_self (n:=c);omega
  by_cases far : 2^c≤2*elmDistance d (2^c)
  · exact (fail.not_gt (hazel_far large far)).elim
  have near : 2^c<2*d := by unfold elmDistance at far;omega
  have le : c≤e := by
    by_contra! gt
    have wide := Nat.pow_le_pow_right (by decide : 0<2) (show e+1≤c by omega)
    rw [pow_succ] at wide
    omega
  obtain ⟨f,df⟩ := dv
  have other : 1<f := by
    rw [df] at proper
    exact lt_of_not_ge (fun h => proper.not_ge ((Nat.mul_le_mul_left _ h).trans (mul_one _).le))
  obtain ⟨q,ex,first,second⟩ := yew_identity (a:=e-c) (c:=c) df.symm (by omega) (by omega)
  refine ⟨f,e-c,q,other,df.symm,by omega,by omega,ex,second,?_⟩
  by_contra! grow
  exact fail.not_gt (hazel_close near (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)) first grow)

theorem laurel_unconditional (size : 7≤M) (cap : R≤M) :
    ∃E : Finset ℕ,E.card≤4*R ∧ (∀e∈E,100*M<e ∧ e≤200*M) ∧
      ∀e : ℕ,100*M<e → e≤200*M → e∉E →
        ∀L d c : ℕ,2*L+2≤R → 1<d → d∣2^e+1 → d<2^e+1 → e<2*c →
          L*2^c<elmDistance d (2^c)^2 ∨ AcaciaPair e d c := by
  let Q := Icc 1 R
  have small : ∀q∈Q,q≤M := fun _ h => (mem_Icc.mp h).2.trans cap
  refine ⟨laurelBand M Q,?_,fun _ h => laurel_interval M Q h,?_⟩
  · have card : Q.card=R := by unfold Q;rw [Nat.card_Icc];omega
    exact (laurel_card (by omega) Q small).trans (by rw [card])
  intro e lo hi good L d c scale big dv proper upper
  by_cases gap : L*2^c<elmDistance d (2^c)^2
  · exact Or.inl gap
  obtain ⟨f,a,q,other,df,split,lt,ex,two,fit⟩ :=
    laurel_witness lo (scale.trans cap) big dv proper upper (le_of_not_gt gap)
  rcases acacia_pair other df split lt two with bound | pair
  · have odd := Nat.odd_iff.mp (acacia_odd two (by omega))
    have hit : q∈Q := mem_Icc.mpr ⟨by omega,by omega⟩
    exact (good (laurel_mem size lo hi df split lt ex two (by omega) bound hit)).elim
  exact Or.inr pair.1

#print axioms laurel_witness
#print axioms laurel_unconditional

end FiveSeedForest
