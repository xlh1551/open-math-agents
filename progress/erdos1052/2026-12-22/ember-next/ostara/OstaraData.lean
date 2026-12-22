import OstaraPower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure Ostara (x z T n k F b r y l a E : ℕ) : Prop extends Nico x z T n k F b r where
  yk : x+y=2^k
  yp : 3≤y
  oy : y%2=1
  yl : 2^(l-1)<y
  yh : y<2^l
  ys : 16*y≤2^k
  ap : 4≤a
  ar : a%4=0
  kl : k=a+l
  ef : F+E=2^b
  ep : 0<E
  el : 2*y*(2^k+x)<4*2^n*E
  eh : 4*2^n*E<2*y*(2^k+x)+5*2^n
  nn : 2^(n-1)=2^(2*r)*2^b
  sumE : x+T+E=2^(2*r)*2^b+2^b

theorem ostara_data (H : Nico x z T n k F b r) :
    ∃ y l a E, Ostara x z T n k F b r y l a E := by
  obtain ⟨y,l,eq,yp,oy,lo,hi,lk,ys,ar⟩ := ostara_distance H
  let E := 2^b-F
  have gap := H.gap
  have kb := H.kb
  have fq := H.fq
  have ef : F+E=2^b := by unfold E;omega
  have nn : 2^(n-1)=2^(2*r)*2^b := by rw [←pow_add,show n-1=2*r+b by omega]
  have id : 2*2^n*(F+E)=(x+y)^2 := by rw [ef,eq,H.scale]
  have te := H.sumF
  refine ⟨y,l,k-l,E,H,eq,yp,oy,lo,hi,ys,by omega,ar,by omega,ef,by omega,?_,?_,nn,by omega⟩
  · rw [←eq]
    nlinarith only [id,H.fl]
  rw [←eq]
  nlinarith only [id,H.fr]

theorem ostara_residue (H : Ostara x z T n k F b r y l a E) :
    (T+E)%15=10 := by
  have rr := H.rr
  have ob := H.ob
  have xm := H.xm
  have rm : 2^(2*r)%15=4 := by rw [nerine_cycle,show 2*r%4=2 by omega];rfl
  have md := H.sumE
  have h := Nat.mul_mod (2^(2*r)) (2^b) 15
  rw [rm,nerine_cycle b] at h
  have p := nerine_cycle b
  rcases (by omega : b%4=1 ∨ b%4=3) with eq|eq <;>
    rw [eq] at h p <;> norm_num at h p <;> omega

theorem ostara_min (H : Ostara x z T n k F b r y l a E) : 6≤E := by
  have ox := H.ox
  have tv := H.ht.valid 0 (by have := H.np;omega)
  have te := H.ht.even 0 (by have := H.np;omega)
  simp only [pow_zero,Nat.div_one] at tv te
  have pos := H.ep
  have md := ostara_residue H
  have tot := H.sumE
  have dvd := dvd_pow_self 2 (show b≠0 by have := H.bp;omega)
  have d := dvd.trans (dvd_mul_left (2^b) (2^(2*r)))
  omega

#print axioms ostara_data
#print axioms ostara_residue
#print axioms ostara_min

end FiveSeedForest
