import HollyDivisor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

inductive Ivy : ℕ → Prop
  | zero : Ivy 0
  | even {z : ℕ} : Ivy z → Ivy (2*z)
  | ones {z : ℕ} : Ivy z → Ivy (16*z+15)

theorem ivy_run (xp : 0<x) (legal : Ivy (x-1)) (m : ℕ) : Ivy (2^(4*m)*x-1) := by
  induction m with
  | zero => simpa using legal
  | succ m ih =>
    have pos : 0<2^(4*m)*x := by positivity
    rw [show 4*(m+1)=4+4*m by omega,pow_add,show (2:ℕ)^4=16 by decide,mul_assoc,
      show 16*(2^(4*m)*x)-1=16*(2^(4*m)*x-1)+15 by omega]
    exact Ivy.ones ih

theorem ivy_next (link : p+1=2^v*x) (phase : v%4=1) (legal : Ivy (x-1)) : Ivy (p-1) := by
  have xp : 0<x := by
    by_contra! bad
    rw [show x=0 by omega,mul_zero] at link
    omega
  rw [show v=1+4*(v/4) by omega,pow_add,pow_one,mul_assoc] at link
  rw [show p-1=2*(2^(4*(v/4))*x-1) by omega]
  exact Ivy.even (ivy_run xp legal _)

theorem ivy_pad (legal : Ivy z) (i : ℕ) : ∃w : ℕ,Ivy w ∧ w/8=z/2^i := by
  have short (x i : ℕ) (h : Ivy x) (small : i<4) : ∃w : ℕ,Ivy w ∧ w/8=x/2^i := by
    interval_cases i <;> norm_num
    · exact ⟨_,h.even.even.even,by omega⟩
    · exact ⟨_,h.even.even,by omega⟩
    · exact ⟨_,h.even,by omega⟩
    · exact ⟨_,h,by omega⟩
  induction legal generalizing i with
  | zero => exact ⟨0,Ivy.zero,by simp⟩
  | @even x h ih =>
    by_cases small : i<4
    · exact short _ _ h.even small
    obtain ⟨w,hw,eq⟩ := ih (i-1)
    refine ⟨w,hw,?_⟩
    rw [eq,show i=1+(i-1) by omega,pow_add,pow_one,←Nat.div_div_eq_div_mul,
      show 2*x/2=x by omega,show 1+(i-1)-1=i-1 by omega]
  | @ones x h ih =>
    by_cases small : i<4
    · exact short _ _ h.ones small
    obtain ⟨w,hw,eq⟩ := ih (i-4)
    refine ⟨w,hw,?_⟩
    rw [eq,show i=4+(i-4) by omega,pow_add,show (2:ℕ)^4=16 by decide,
      ←Nat.div_div_eq_div_mul,show (16*x+15)/16=x by omega,show 4+(i-4)-4=i-4 by omega]

#print axioms ivy_run
#print axioms ivy_next
#print axioms ivy_pad

end FiveSeedForest
