import ThymeSides

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem thyme_bound (big : 1<d) (dv : d∣2^e+1) (proper : d<2^e+1)
    (hp : 1≤h) (near : elmDistance d (2^j)*2^h≤2^j) :
    elmDistance e (2*j)^2<(2*e-elmDistance e (2*j))*(e+2-4*h) ∨ ThymeException e d j h := by
  obtain ⟨ee,jp,je⟩ := rose_range big dv proper hp near
  by_cases high : 2≤h
  · obtain ⟨f,df⟩ := dv
    have other : 1<f := by
      rw [df] at proper
      exact lt_of_not_ge (fun h => proper.not_ge ((Nat.mul_le_mul_left _ h).trans (mul_one _).le))
    rcases lt_trichotomy e (2*j) with up|half|down
    · rw [show elmDistance e (2*j)=j-(e-j) by unfold elmDistance;omega]
      exact thyme_upper df.symm (by omega) (by omega) big other high near
    · left
      have sqr := rose_middle df.symm half big high near
      have lim : 2*h-1<j := by
        by_contra! no
        rw [sq] at sqr
        exact sqr.not_ge (Nat.mul_le_mul no no)
      rw [show elmDistance e (2*j)=0 by unfold elmDistance;omega,zero_pow (by decide : (2:ℕ)≠0)]
      exact Nat.mul_pos (by omega) (by omega)
    rw [show elmDistance e (2*j)=e-j-j by unfold elmDistance;omega]
    exact thyme_lower ((mul_comm _ _).trans df.symm) (by omega) (by omega) big high near
  left
  have lo : elmDistance e (2*j)≤e+2-4*h := by unfold elmDistance;omega
  rw [sq]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ lo)
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

theorem thyme_sharp (high : 7≤v) :
    ∃d f : ℕ,d*f=2^(5*v)+1 ∧ 1<d ∧ 1<f ∧
      elmDistance d (2^v)*2^v≤2^v ∧ elmDistance f (2^(4*v))*2^v≤2^(4*v) ∧
      ¬RoseException (5*v) d v v ∧ ¬RoseException (5*v) f (4*v) v ∧
      (2*(5*v)-3*v)*(5*v+2-4*v)≤(3*v)^2 := by
  obtain ⟨d,f,eq,big,other,_,dn,fn,nd,nf,_⟩ := rose_sharp (show 0<v by omega)
  refine ⟨d,f,eq,big,other,dn,fn,nd,nf,?_⟩
  rw [show 2*(5*v)-3*v=7*v by omega, show 5*v+2-4*v=v+2 by omega]
  nlinarith only [Nat.mul_le_mul_left v high]

#print axioms thyme_bound
#print axioms thyme_sharp

end FiveSeedForest
