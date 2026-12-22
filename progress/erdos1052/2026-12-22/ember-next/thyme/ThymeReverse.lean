import RoseSharp
import Mathlib.Data.Int.ModEq

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {x y z t : ℤ}

theorem thyme_run (H : RoseState u q v x (-1))
    (cap : q<2^k) (sqbd : 2^u≤q^2) (uk : u≤2*k)
    (fit : 1+k+v≤u+2*b) (lx : x.natAbs<2^b)
    (up : 0<u) (nv : n*u≤v) :
    ∃X Y : ℤ,RoseState u q (v-n*u) X Y ∧ X.natAbs*2^(n*u)<2^(b+n*k) ∧
      (q:ℤ)^n*Y ≡ -1 [ZMOD (2:ℤ)^u] ∧ (n=0 → X=x ∧ Y= -1) := by
  induction n with
  | zero =>
    refine ⟨x,-1,by simpa using H,by simpa using lx,by simp,fun _ => ⟨rfl,rfl⟩⟩
  | succ n ih =>
    rw [Nat.succ_mul] at nv
    obtain ⟨X,Y,S,ls,rev,_⟩ := ih (by omega)
    have ur : u≤v-n*u := by omega
    have dv := rose_div S
    rw [min_eq_right ur] at dv
    obtain ⟨Z,id⟩ := dv
    rw [Nat.succ_mul,Nat.succ_mul,show v-(n*u+u)=v-n*u-u by omega,←add_assoc b]
    refine ⟨Z,X,rose_step S up ur id,rose_size S id cap sqbd (rose_fit fit uk n (by omega)) ls,?_,by simp⟩
    rw [pow_succ,mul_assoc]
    apply Int.ModEq.trans _ rev
    apply Int.ModEq.mul_left
    apply Int.modEq_iff_dvd.mpr
    rw [show Y-(q:ℤ)*X= -(2^u*Z) by linarith only [id]]
    exact dvd_neg.mpr (dvd_mul_right _ _)

theorem thyme_terminal (H : RoseState u q w x y) (wu : w≤u) (oq : Odd q)
    (id : (q:ℤ)*x-y=(2:ℤ)^w*z) (m1 : m≤w) (m2 : m≤u-w) :
    ∃t : ℤ, 0<t ∧ 1+x*z=2^m*t ∧
      (q:ℤ)*t=2^(u-w-m)*x^2+2^(w-m)*z^2 := by
  have eq := rose_terminal H wu id
  have lx : x≠0 := fun h => H.left (by rw [h];exact dvd_zero _)
  have pos : 0<(q:ℤ)*(1+x*z) := by
    rw [←eq]
    exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have dv : (2:ℤ)^m∣(q:ℤ)*(1+x*z) := by
    rw [←eq]
    exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ m2) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ m1) _)
  have cop : IsCoprime (2:ℤ) (q:ℤ) := by
    obtain ⟨i,hi⟩ := oq
    exact ⟨-(i:ℤ),1,by rw [hi];push_cast;ring⟩
  obtain ⟨t,et⟩ := cop.pow_left.dvd_of_dvd_mul_left dv
  rw [et] at pos eq
  refine ⟨t,pos_of_mul_pos_right (pos_of_mul_pos_right pos (by positivity)) (by positivity),et,?_⟩
  apply mul_left_cancel₀ (by positivity : (2:ℤ)^m≠0)
  rw [mul_left_comm _ (q:ℤ),mul_add,←mul_assoc _ _ (x^2),←mul_assoc _ _ (z^2),←pow_add,←pow_add,
    Nat.add_sub_of_le m2,Nat.add_sub_of_le m1]
  exact eq.symm

#print axioms thyme_run
#print axioms thyme_terminal

end FiveSeedForest
