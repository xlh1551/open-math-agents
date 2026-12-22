import AcaciaUnit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def AcaciaPair (e d c : ℕ) : Prop :=
  ∃u : ℕ,2≤u ∧ e=3*u ∧ ((c=u ∧ d=2^u+1) ∨ (c=2*u ∧ d+2^u=2^(2*u)+1))

theorem acacia_rigid (other : 1<f) (large : 2≤u)
    (eq : 2^u*elmDistance f (2^a)^2+1=f) : a=u ∧ f=2^u+1 := by
  have au := acacia_unit other large eq
  subst a
  refine ⟨rfl,?_⟩
  have size : 4≤2^u := Nat.pow_le_pow_right (by decide : 0<2) large
  let D := elmDistance f (2^u)
  have dn : D≠0 := by
    intro zero
    change 2^u*D^2+1=f at eq
    rw [zero] at eq
    norm_num at eq
    omega
  have step : D≤D^2 := by nlinarith [show 1≤D by omega]
  have one := Nat.mul_le_mul_left (2^u) step
  have two := Nat.mul_le_mul_right (D-1) size
  have add : 2^u*(D-1)+2^u=2^u*D := by rw [←Nat.mul_succ,show (D-1).succ=D by omega]
  have le : f≤D+2^u := by unfold D elmDistance;omega
  change 2^u*D^2+1=f at eq
  have done : D=1 := by omega
  rw [done,one_pow,mul_one] at eq
  exact eq.symm

theorem acacia_pair (other : 1<f) (df : d*f=2^e+1) (split : e=a+c) (lt : a<c)
    (eq : 2^(c-a)*elmDistance f (2^a)^2+1=f*q) :
    2^(c-a)≤2*q^2 ∨ (AcaciaPair e d c ∧ AcaciaPair e f a) := by
  by_cases bound : 2^(c-a)≤2*q^2
  · exact Or.inl bound
  have q1 : q=1 := by
    rcases acacia_norm eq (by omega) with h|h
    · omega
    exact h.1
  subst q
  rw [mul_one] at eq
  have large : 2≤c-a := by
    by_contra! h
    rw [show c-a=1 by omega] at bound
    exact bound (by decide)
  obtain ⟨au,form⟩ := acacia_rigid other large eq
  have ce : c=2*a := by omega
  have ee : e=3*a := by omega
  rw [←au] at form
  refine Or.inr ⟨⟨a,by omega,ee,Or.inr ⟨ce,?_⟩⟩,⟨a,by omega,ee,Or.inl ⟨rfl,form⟩⟩⟩
  rw [form,ee,mul_comm 3 a,pow_mul] at df
  rw [mul_comm 2 a,pow_mul]
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0<2^a+1)
  nlinarith only [df]

theorem acacia_positive (big : 1<d) (df : d*f=2^e+1) (ep : 0<e) (c : ℕ) :
    1≤elmDistance d (2^c) := by
  by_contra! h
  have same : d=2^c := by unfold elmDistance at h;omega
  have cp : c≠0 := by intro eq;rw [eq,pow_zero] at same;omega
  rw [same] at df
  have := dvd_mul_of_dvd_left (dvd_pow_self 2 cp) f
  have := dvd_pow_self 2 (by omega : e≠0)
  omega

#print axioms acacia_rigid
#print axioms acacia_pair
#print axioms acacia_positive

end FiveSeedForest
