import SorrelCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

set_option exponentiation.threshold 20000

theorem sorrel_divisor (A : IvyInput e) (ep : e.Prime) (high : 100*M<e)
    (good : e∉sorrelE M) (scale : 2*L+2≤M)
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
  obtain ⟨q,_,first,_,_⟩ := A d f (e-c) c big other df.symm (by omega) (by omega)
  have grow : 2*L+2<q := by
    by_contra! small
    obtain ⟨r,excess,link,_⟩ := yew_identity (a:=e-c) (c:=c) df.symm (by omega) (by omega)
    have rq := Nat.eq_of_mul_eq_mul_left (by omega : 0<d) (link.symm.trans first)
    subst r
    exact good (sorrel_mem A ep high big other df.symm (by omega) (by omega) excess (small.trans scale))
  exact hazel_close near (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)) first grow

theorem sorrel_exceptions (pos : 0<M) :
    ∃E : Finset ℕ,E.card^32≤2^17687*M^45 ∧
      ∀e : ℕ,IvyInput e → e.Prime → 100*M<e → e∉E →
      ∀L d c : ℕ,2*L+2≤M → 1<d → d∣2^e+1 → d<2^e+1 → e<2*c →
      L*2^c<elmDistance d (2^c)^2 :=
  ⟨sorrelE M,sorrel_power pos,fun _ A ep high good _ _ _ => sorrel_divisor A ep high good⟩

theorem sorrel_squares (pos : 0<t) :
    ∃E : Finset ℕ,E.card^16≤2^8844*t^45 ∧
      ∀e : ℕ,IvyInput e → e.Prime → 100*t^2<e → e∉E →
      ∀L d c : ℕ,2*L+2≤t^2 → 1<d → d∣2^e+1 → d<2^e+1 → e<2*c →
      L*2^c<elmDistance d (2^c)^2 := by
  obtain ⟨E,cap,done⟩ := sorrel_exceptions (by positivity : 0<t^2)
  refine ⟨E,?_,done⟩
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  rw [←pow_mul,mul_pow,←pow_mul,←pow_mul]
  rw [←pow_mul t,mul_comm 2 45] at cap
  exact cap.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 17687≤8844*2)))

#print axioms sorrel_divisor
#print axioms sorrel_exceptions
#print axioms sorrel_squares

end FiveSeedForest
