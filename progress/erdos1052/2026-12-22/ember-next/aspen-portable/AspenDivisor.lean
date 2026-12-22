import AspenPattern

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

def AspenInput (e : ℕ) : Prop :=
  ∀d f a c : ℕ,1<d → 1<f → d*f=2^e+1 → e=a+c → a<c →
    ∃q : ℕ, 9≤q ∧ elmDistance d (2^c)^2+2^(c-a)=d*q ∧
      2^(c-a)*elmDistance f (2^a)^2+1=f*q ∧
      (100*q<e → e≤4*2^(c-a)+q+4 ∧
        ∀b v : ℕ,f ≡ b [MOD 8*2^v] → 2*2^v≤b → b<3*2^v → False)

theorem aspen_limit (nine : 9≤q) (eq : 2^u*elmDistance f (2^a)^2+1=f*q)
    (side : 100*q<e → e≤4*2^u+q+4 ∧
      ∀b v : ℕ,f ≡ b [MOD 8*2^v] → 2*2^v≤b → b<3*2^v → False) :
    e<2^(8*q^5) := by
  have sz := aspen_size nine
  have width := Nat.lt_two_pow_self (n:=7*q^5)
  have room := Nat.pow_le_pow_right (by decide : 0<2) (show 7*q^5+3≤8*q^5 by omega)
  rw [pow_add _ _ 3] at room
  by_cases big : 100*q<e
  · obtain ⟨fit,no⟩ := side big
    have cap := Nat.pow_le_pow_right (by decide : 0<2) (aspen_gap nine eq no).le
    omega
  omega

theorem aspen_uniform (A : AspenInput e) (big : 1<d) (large : 1<f)
    (df : d*f=2^e+1) (split : e=a+c) (lt : a<c) :
    ∃q : ℕ, d+2^(c-a)*f=2*2^c+q ∧ 9≤q ∧ e<2^(8*q^5) ∧
      elmDistance d (2^c)^2+2^(c-a)=d*q ∧
      2^(c-a)*elmDistance f (2^a)^2+1=f*q := by
  obtain ⟨q,nine,first,second,side⟩ := A d f a c big large df split lt
  obtain ⟨r,eq,link,_⟩ := yew_identity df split lt
  have same := Nat.eq_of_mul_eq_mul_left (by omega : 0<d) (link.symm.trans first)
  subst r
  exact ⟨q,eq,nine,aspen_limit nine second side,first,second⟩

theorem aspen_divisor (A : AspenInput e) (high : 2^(8*(2*L+2)^5)≤e)
    (big : 1<d) (dv : d∣2^e+1) (proper : d<2^e+1) (upper : e<2*c) :
    L*2^c<elmDistance d (2^c)^2 := by
  have large : 4*L<2^c := by
    have ub := Nat.pow_le_pow_right (by omega : 0<2*L+2) (show 1≤5 by decide)
    rw [pow_one] at ub
    have := Nat.lt_two_pow_self (n:=8*(2*L+2)^5)
    have := Nat.lt_two_pow_self (n:=c)
    omega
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
  obtain ⟨q,_,_,cap,first,_⟩ := aspen_uniform (a:=e-c) (c:=c) A big other df.symm
    (by omega) (by omega)
  have grow : 2*L+2<q := by
    by_contra! small
    exact cap.not_ge ((Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left small 5))).trans high)
  exact hazel_close near (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)) first grow

#print axioms aspen_limit
#print axioms aspen_uniform
#print axioms aspen_divisor

end FiveSeedForest
