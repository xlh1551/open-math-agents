import AcaciaSharp
import AspenDivisor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def AcaciaInput (e : ℕ) : Prop :=
  ∀d f a c : ℕ,1<d → 1<f → d*f=2^e+1 → e=a+c → a<c →
    ∃q : ℕ, 1<q ∧ elmDistance d (2^c)^2+2^(c-a)=d*q ∧
      2^(c-a)*elmDistance f (2^a)^2+1=f*q ∧ (100*q<e → e≤4*2^(c-a)+q+4)

theorem acacia_from_aspen (A : AspenInput e) : AcaciaInput e := by
  intro d f a c big large df split lt
  obtain ⟨q,nine,first,second,side⟩ := A d f a c big large df split lt
  exact ⟨q,by omega,first,second,fun h => (side h).1⟩

theorem acacia_limit (big : 1<q) (pos : 0<u) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (side : 100*q<e → e≤4*2^u+q+4) : e≤max (100*q) (4*q^2+q+4) := by
  have := acacia_bound big pos eq
  by_cases high : 100*q<e
  · have := side high
    omega
  omega

theorem acacia_divisor (A : AcaciaInput e) (high : 100*(2*L+2)<e)
    (wide : 4*(2*L+2)^2+(2*L+2)+4<e)
    (big : 1<d) (dv : d∣2^e+1) (proper : d<2^e+1) (upper : e<2*c) :
    L*2^c<elmDistance d (2^c)^2 := by
  have large : 4*L<2^c := by have := Nat.lt_two_pow_self (n:=c);omega
  by_cases far : 2^c≤2*elmDistance d (2^c)
  · exact hazel_far large far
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
  obtain ⟨q,qp,first,second,side⟩ := A d f (e-c) c big other df.symm (by omega) (by omega)
  have grow : 2*L+2<q := by
    by_contra! small
    have := acacia_limit qp (by omega) second side
    have := Nat.pow_le_pow_left small 2
    omega
  exact hazel_close near (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)) first grow

#print axioms acacia_from_aspen
#print axioms acacia_limit
#print axioms acacia_divisor

end FiveSeedForest
