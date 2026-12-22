import LantanaShape

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 330000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lantana_phase (H : LantanaSides e d j h u q C r t m v b)
    (ou : u%2=1) (orr : r%2=1) (oh : h%2=1)
    (scale : 2*k+4*h=e+u) (fac : e=p*r) (cl : p%8=3)
    (test : (r%4=1 ∧ (r/2+(u+3)/2)%4=(r+(t-b))%4) ∨
      (r%4=3 ∧ (r/2+(u+3)/2)%4=(r+(t-b)+1)%4)) :
    LantanaPhase k t v C := by
  have er : e%8=(3*r)%8 := by
    rw [fac,Nat.mul_mod p r,cl,Nat.mul_mod 3 r]
  have key : (k+v+2)%4=(t+r)%4 := by
    have sum : 2*t=u+r+2*v := by
      rcases H with ⟨_,_,_,L⟩|⟨_,_,_,tm,_,eq⟩ <;> omega
    clear H fac cl test
    omega
  have shape : ((r/2+(u+3)/2)+(v))=r+(t-b)+1 ∨
      ((r/2+(u+3)/2)=r+(t-b)+1+v ∧ C=1) := by
    rcases H with ⟨cc,_,bt,L⟩|⟨_,_,br,tm,mz,eq⟩
    · rcases L with ⟨tu,mr,ur⟩|⟨tr,mu,ru⟩
      · right;exact ⟨by omega,cc⟩
      left;omega
    left;omega
  clear H er fac cl scale oh ou orr
  have pieces : (v%4=3 ∧ C=1 ∧ r%4=1) ∨ (v%4=1 ∧ r%4=1) ∨ (v%4=0 ∧ r%4=3) := by
    generalize r/2+(u+3)/2=L at test shape
    generalize r+(t-b)=B at test shape
    clear key
    rcases test with ⟨hr,h⟩|⟨hr,h⟩ <;> rcases shape with h'|⟨h',hc⟩ <;> omega
  clear test shape
  unfold LantanaPhase
  rcases pieces with ⟨a,c,b'⟩|⟨a,b'⟩|⟨a,b'⟩
  · exact Or.inl ⟨a,c,by omega⟩
  · exact Or.inr (Or.inl ⟨a,by omega⟩)
  exact Or.inr (Or.inr ⟨a,by omega⟩)

theorem lantana_equations (P : LantanaPower t m v b C)
    (mid : r/2+(u+3)/2=m+v+1) (top : 1+2^u+2^r*C=C+2^t+2^m) :
    (2^(r/2+(u+3)/2)+q=1+2^u+2^r*C → q=C+2^m*(2^v-1)^2) ∧
    (q=1+2^u+2^r*C+2^(r/2+(u+3)/2) → q=C+2^m*(2^v+1)^2) := by
  have pow := (lantana_pow P).2.2
  rw [mid,pow_succ',pow_add,top,pow]
  constructor
  · intro eq
    have add : 2^v-1+1=2^v :=
      Nat.sub_add_cancel (show 1≤2^v from (show 0<2^v by positivity))
    have sq : (2^v-1)^2+2*2^v=(2^v)^2+1 := by nlinarith only [congrArg (· ^ 2) add,add]
    nlinarith only [eq,congrArg (2^m*·) sq]
  intro eq
  rw [eq]
  ring

#print axioms lantana_phase
#print axioms lantana_equations

end FiveSeedForest
