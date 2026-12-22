import MuscariStep

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P Q : ℕ} {x : ℤ}

theorem mu_combine (gain : a*2^u*P≤c*2^k*Q)
    (bound : c*2^(n*u)*P^(n-1)<2^(b+n*k)*Q^(n-1)) (qp : 0<Q) (np : n≠0) :
    a*2^((n+1)*u)*P^n<2^(b+(n+1)*k)*Q^n := by
  calc
    _ = a*2^u*P * (2^(n*u)*P^(n-1)) := by
      have h : P^n=P^(n-1)*P := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤n)]
      rw [add_mul,one_mul,pow_add,h]
      ring
    _ ≤ c*2^k*Q * (2^(n*u)*P^(n-1)) := Nat.mul_le_mul_right _ gain
    _ = c*2^(n*u)*P^(n-1)*(2^k*Q) := by ring
    _ < 2^(b+n*k)*Q^(n-1)*(2^k*Q) := Nat.mul_lt_mul_of_pos_right bound (by positivity)
    _ = _ := by
      rw [add_mul,one_mul,←add_assoc b,pow_add 2 (b+n*k)]
      have h : Q^n=Q^(n-1)*Q := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤n)]
      rw [h]
      ring

theorem mu_run (H : RoseState u q v x (-1))
    (xp : 0<x) (cap : q<2^k) (strong : 4*2^u<q^2) (lx : x.natAbs<2^b)
    (up : 0<u) (kg : 2*k=u+g) (weight : MuWeight P Q q k g) (qp : 0<Q) (nv : n*u≤v) :
    ∃X Y : ℤ,RoseState u q (v-n*u) X Y ∧ X.natAbs*2^(n*u)<2^(b+n*k) ∧
      X.natAbs*2^(n*u)*P^(n-1)<2^(b+n*k)*Q^(n-1) ∧
      (n≠0 → (2:ℤ)^k*X≤(2:ℤ)^g*Y) ∧ 0<X ∧ -1≤Y ∧ 2*Y≤(q:ℤ)*X := by
  induction n with
  | zero =>
    refine ⟨x,-1,by simpa using H,by simpa using lx,by simpa using lx,by simp,xp,le_rfl,?_⟩
    have : 0≤(q:ℤ)*x := by positivity
    omega
  | succ n ih =>
    rw [Nat.succ_mul] at nv
    obtain ⟨X,Y,S,ls,weighted,back,xpos,ypos,cone⟩ := ih (by omega)
    have ur : u≤v-n*u := by omega
    have dv := rose_div S
    rw [min_eq_right ur] at dv
    obtain ⟨Z,id⟩ := dv
    obtain ⟨zp,zc,sz⟩ := gardenia_step xpos ypos cone cap strong le_rfl id ls
    have saved := mu_step xpos ypos cap id kg
    have step : Z.natAbs*2^((n+1)*u)*P^n<2^(b+(n+1)*k)*Q^n := by
      by_cases np : n=0
      · subst n
        simpa using sz
      exact mu_combine (mu_gain xpos zp cap id (back np) weight) weighted qp np
    rw [Nat.succ_mul,Nat.succ_mul,show v-(n*u+u)=v-n*u-u by omega,←add_assoc b]
    rw [Nat.succ_mul,Nat.succ_mul,←add_assoc b] at step
    exact ⟨Z,X,rose_step S up ur id,sz,step,fun _ => saved,zp,by omega,zc⟩

#print axioms mu_combine
#print axioms mu_run

end FiveSeedForest
