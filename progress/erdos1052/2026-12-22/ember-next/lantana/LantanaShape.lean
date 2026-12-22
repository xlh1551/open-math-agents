import LantanaFive

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def LantanaSides (e d j h u q C r t m v b : ℕ) : Prop :=
  (C=1 ∧ PeonyLower e d j h u q ∧ b=t ∧
    ((t=u ∧ m=r ∧ u=r+2*v) ∨ (t=r ∧ m=u ∧ r=u+2*v))) ∨
  (C=2^u ∧ (∃ f x, u=j-x ∧ NettleUpper e d f x j h q) ∧
    b=r ∧ t=u+r ∧ m=0 ∧ u+r=2*v)

theorem lantana_sides (H : KalmiaSide e d j h u q C) (ou : u%2=1) (orr : r%2=1) :
    ∃ t m v b, LantanaSides e d j h u q C r t m v b := by
  rcases H with ⟨cc,W⟩|⟨cc,W⟩
  · rcases le_total r u with le|le
    · exact ⟨u,r,(u-r)/2,u,Or.inl ⟨cc,W,rfl,Or.inl ⟨rfl,rfl,by omega⟩⟩⟩
    exact ⟨r,u,(r-u)/2,r,Or.inl ⟨cc,W,rfl,Or.inr ⟨rfl,rfl,by omega⟩⟩⟩
  exact ⟨u+r,0,(u+r)/2,r,Or.inr ⟨cc,W,rfl,rfl,rfl,by omega⟩⟩

theorem lantana_shape (H : LantanaSides e d j h u q C r t m v b)
    (ou : u%2=1) (orr : r%2=1) (rr : 7≤r) :
    LantanaPower t m v b C ∧ t+m=u+r ∧ r/2+(u+3)/2=m+v+1 ∧
    1+2^u+2^r*C=C+2^t+2^m ∧
    (m=0 → ∃ f x,C=2^(j-x) ∧ NettleUpper e d f x j h q) := by
  rcases H with ⟨rfl,_,bt,L⟩|⟨rfl,⟨f,x,ux,W⟩,br,tm,mz,eq⟩
  · have top : t=m+2*v := by omega
    have odd : t%2=1 := by omega
    have bound : 7≤t := by omega
    refine ⟨⟨top,by omega,by omega,by omega,by rw [bt,Nat.sub_self,pow_zero],Or.inr bt⟩,
      by omega,by omega,?_,by intro;exfalso;omega⟩
    rw [mul_one]
    rcases L with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> omega
  refine ⟨⟨by omega,by omega,by omega,by omega,by rw [show t-b=u by omega],Or.inl mz⟩,
    by omega,by omega,?_,fun _ => ⟨f,x,by rw [ux],W⟩⟩
  rw [←pow_add,show r+u=t by omega,mz,pow_zero]
  omega

#print axioms lantana_sides
#print axioms lantana_shape

end FiveSeedForest
