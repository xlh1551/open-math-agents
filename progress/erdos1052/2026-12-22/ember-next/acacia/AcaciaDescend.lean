import AcaciaCore

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def AcaciaEnd (u k : ℕ) (X Y : ℤ) : Prop :=
  ∃t : ℕ,k=u*t ∧ (t=0 → Y=0) ∧ ∃σ w : ℤ,(σ=1 ∨ σ= -1) ∧
    X+Y+2^u*((t-1:ℕ):ℤ)=σ+2*2^u*w

theorem acacia_stop {X Y Q : ℤ} (qo : Odd Q) (qp : 0<Q) (cop : IsCoprime X Y)
    (odd : Odd (X+Q*Y)) (eq : X^2+Q*X*Y+2^u*Y^2=Q*2^k) (lt : k<u) :
    2^u≤Q^2 ∨ Q=1 ∧ AcaciaEnd u k X Y := by
  by_cases yz : Y=0
  · subst Y
    norm_num at eq
    obtain ⟨p,s,link⟩ := cop
    simp only [mul_zero,add_zero] at link
    have pn : p≠0 := by intro h;rw [h,zero_mul] at link;omega
    have small : X^2≤1 := calc
      X^2 ≤ p^2*X^2 := le_mul_of_one_le_left (sq_nonneg _) (acacia_one pn)
      _ = 1 := by rw [←mul_pow,link,one_pow]
    have base : (1:ℤ)≤2^k := one_le_pow₀ (by decide)
    have hit := le_mul_of_one_le_right qp.le base
    have q1 : Q=1 := by omega
    rw [q1,one_mul] at eq
    have k0 : k=0 := by
      by_contra h
      have := dvd_pow_self (2:ℤ) h
      omega
    rw [k0,pow_zero] at eq
    refine Or.inr ⟨q1,0,by omega,fun _ => rfl,X,0,?_,by simp⟩
    exact sq_eq_one_iff.mp eq
  obtain ⟨Z,rfl⟩ := acacia_extract odd eq lt.le le_rfl
  have bp : (2:ℤ)^k*2^(u-k)=2^u := by rw [←pow_add,Nat.add_sub_of_le lt.le]
  have link : 2^k*Z^2+2^(u-k)*Y^2=Q*(1-Z*Y) := by
    apply mul_left_cancel₀ (by positivity : (2:ℤ)^k≠0)
    rw [mul_add,←mul_assoc _ (2^(u-k):ℤ),bp]
    linear_combination eq
  have zn : Z≠0 := by
    intro h
    rw [h,zero_mul,sub_zero,mul_one,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add] at link
    have ev := dvd_mul_of_dvd_left (dvd_pow_self (2:ℤ) (by omega : u-k≠0)) (Y^2)
    obtain ⟨n,hn⟩ := qo
    omega
  exact Or.inl (bp ▸ acacia_estimate zn yz link)

theorem acacia_lift {Z Y : ℤ} (le : u≤k) (yo : Odd Y) (even : u≤k-u → (2:ℤ)∣Z+Y)
    (prev : AcaciaEnd u (k-u) (Z+Y) (-Z)) : AcaciaEnd u k (2^u*Z) Y := by
  obtain ⟨t,tk,zero,σ,w,sign,eq⟩ := prev
  refine ⟨t+1,by rw [mul_add,mul_one];omega,by omega,σ,?_⟩
  rw [Nat.add_sub_cancel]
  by_cases tz : t=0
  · have z0 := zero tz
    refine ⟨w,sign,?_⟩
    rw [show Z=0 by omega,tz] at eq ⊢
    simpa using eq
  have ev : 2∣Z+Y := by
    apply even
    rw [tk]
    exact Nat.le_mul_of_pos_right u (by omega)
  obtain ⟨n,hn⟩ := yo
  obtain ⟨i,hi⟩ := ev
  refine ⟨w+(i-n),sign,?_⟩
  have sub : ((t-1:ℕ):ℤ)=(t:ℤ)-1 := by omega
  rw [sub] at eq
  linear_combination eq + 2^u*hi - 2^u*hn

theorem acacia_descent {X Y Q : ℤ} (pos : 0<u) (qo : Odd Q) (qp : 0<Q)
    (cop : IsCoprime X Y) (odd : Odd (X+Q*Y))
    (eq : X^2+Q*X*Y+2^u*Y^2=Q*2^k) :
    2^u≤Q^2 ∨ Q=1 ∧ AcaciaEnd u k X Y := by
  induction k using Nat.strong_induction_on generalizing X Y with
  | h k ih =>
    rcases lt_or_ge k u with lt | le
    · exact acacia_stop qo qp cop odd eq lt
    obtain ⟨Z,rfl⟩ := acacia_extract odd eq le_rfl le
    obtain ⟨cp,od,link⟩ := acacia_step pos cop odd eq le
    rcases ih (k-u) (by omega) cp od link with bound | ⟨rfl,prev⟩
    · exact Or.inl bound
    refine Or.inr ⟨rfl,?_⟩
    have yo : Odd Y := by simpa [add_assoc] using od
    have even : u≤k-u → (2:ℤ)∣Z+Y := by
      intro high
      have dv := acacia_extract od link le_rfl high
      simpa using (dvd_pow_self (2:ℤ) (by omega : u≠0)).trans dv
    rw [one_mul] at prev
    exact acacia_lift le yo even prev

#print axioms acacia_stop
#print axioms acacia_lift
#print axioms acacia_descent

end FiveSeedForest
