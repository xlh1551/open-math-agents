import IvyScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem ivy_phase (link : p+1=2^v*x) (here : p%5=1) (next : x%5=1) : v%4=1 := by
  have loop : 2^v ≡ 2^(v%4) [MOD 5] := by
    calc
      _ = 2^(v%4+4*(v/4)) := by rw [Nat.mod_add_div]
      _ ≡ 2^(v%4) [MOD 5] := by
        rw [pow_add,pow_mul]
        simpa using (((by decide : (2:ℕ)^4 ≡ 1 [MOD 5]).pow (v/4)).mul_left (2^(v%4)))
  have mod5 : (p+1)%5=(2^(v%4)*x)%5 := by rw [link];exact loop.mul_right _
  rw [Nat.mul_mod,next] at mod5
  have h : v%4=0 ∨ v%4=1 ∨ v%4=2 ∨ v%4=3 := by omega
  rcases h with h|h|h|h <;> rw [h] at mod5 <;> norm_num at mod5 <;> omega

theorem ivy_path (U : Finset ℕ)
    (step : ∀p∈U,∃v x : ℕ,p+1=2^v*x ∧ x<p ∧ x%8≠3 ∧ (x=1 ∨ x∈U))
    (phase : ∀p∈U,p%5=1) (mem : f∈U) : Ivy (f-1) := by
  induction f using Nat.strong_induction_on with
  | h p ih =>
    obtain ⟨v,x,link,lt,_,child⟩ := step p mem
    have next : x%5=1 := child.elim (fun eq => by rw [eq]) (phase x)
    apply ivy_next link (ivy_phase link (phase p mem) next)
    rcases child with one|xm
    · rw [one];exact Ivy.zero
    exact ih x lt xm

theorem ivy_small (eq : 2^u*elmDistance f (2^a)^2+1=f*q) (scale : q≤2^u) :
    (2^a-f)^2<4*2^a := by
  by_cases le : 2^a≤f
  · rw [Nat.sub_eq_zero_of_le le];simp
  have low : elmDistance f (2^a)^2<f := by
    apply Nat.lt_of_mul_lt_mul_left (show 2^u*elmDistance f (2^a)^2<2^u*f from ?_)
    rw [mul_comm _ f]
    exact lt_of_lt_of_le (show 2^u*elmDistance f (2^a)^2<f*q from eq.le)
      (Nat.mul_le_mul_left f scale)
  unfold elmDistance at low
  rw [Nat.sub_eq_zero_of_le (by omega : f≤2^a)] at low
  simp only [zero_add] at low
  omega

def IvyInput (e : ℕ) : Prop :=
  ∀d f a c : ℕ,1<d → 1<f → d*f=2^e+1 → e=a+c → a<c →
    ∃q : ℕ, 9≤q ∧ elmDistance d (2^c)^2+2^(c-a)=d*q ∧
      2^(c-a)*elmDistance f (2^a)^2+1=f*q ∧
      (100*q<e → e≤4*2^(c-a)+q+4 ∧ HollyAvoid f ∧ (q≤2^(c-a) → Ivy (f-1)))

#print axioms ivy_phase
#print axioms ivy_path
#print axioms ivy_small

end FiveSeedForest
