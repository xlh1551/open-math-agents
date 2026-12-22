import GardeniaStep

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}


variable {x y z t : ℤ}

theorem gardenia_run (H : RoseState u q v x (-1))
    (xp : 0<x) (cap : q<2^k) (strong : 4*2^u<q^2) (lx : x.natAbs<2^b)
    (up : 0<u) (nv : n*u≤v) :
    ∃X Y : ℤ,RoseState u q (v-n*u) X Y ∧ X.natAbs*2^(n*u)<2^(b+n*k) ∧
      (q:ℤ)^n*Y ≡ -1 [ZMOD (2:ℤ)^u] ∧ (n=0 → Y= -1) ∧ 0<X ∧ -1≤Y ∧ 2*Y≤(q:ℤ)*X := by
  induction n with
  | zero =>
    refine ⟨x,-1,by simpa using H,by simpa using lx,by simp,fun _ => rfl,xp,le_rfl,?_⟩
    have : 0≤(q:ℤ)*x := by positivity
    omega
  | succ n ih =>
    rw [Nat.succ_mul] at nv
    obtain ⟨X,Y,S,ls,rev,_,xpos,ypos,cone⟩ := ih (by omega)
    have ur : u≤v-n*u := by omega
    have dv := rose_div S
    rw [min_eq_right ur] at dv
    obtain ⟨Z,id⟩ := dv
    obtain ⟨zp,zc,sz⟩ := gardenia_step xpos ypos cone cap strong le_rfl id ls
    rw [Nat.succ_mul,Nat.succ_mul,show v-(n*u+u)=v-n*u-u by omega,←add_assoc b]
    refine ⟨Z,X,rose_step S up ur id,sz,?_,by simp,zp,by omega,zc⟩
    rw [pow_succ,mul_assoc]
    apply Int.ModEq.trans _ rev
    apply Int.ModEq.mul_left
    apply Int.modEq_iff_dvd.mpr
    rw [show Y-(q:ℤ)*X= -(2^u*Z) by linarith only [id]]
    exact dvd_neg.mpr (dvd_mul_right _ _)

#print axioms gardenia_run

end FiveSeedForest
