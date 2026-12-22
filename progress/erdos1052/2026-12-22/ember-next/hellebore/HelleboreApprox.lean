import HelleboreTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {J : ℕ}

def HbApprox (e u g n : ℕ) : Prop :=
  ∃ k : ℕ, (k=6*n+4 ∨ k=6*n+5 ∨ k=6*n+7 ∨ k=6*n+8) ∧
    u*elmDistance (3*e) (k*u)<2*hbSlack e u g

theorem hb_approx (H : HbTerminal u g q n w m J A C a b T)
    (split : e=2*(n*u+w)+u) (gp : 3≤g) (up : 0<u) (slack : u*g<hbSlack e u g) :
    HbApprox e u g n := by
  obtain ⟨mid,far⟩ := hb_near H split gp up slack
  rcases H.side with ⟨eq,_⟩|⟨eq,_⟩
  · by_cases h : u≤3*m+2
    · refine ⟨6*n+5,.inr (.inl rfl),?_⟩
      rw [show elmDistance (3*e) ((6*n+5)*u)=elmDistance (6*m) (2*u) by
        rw [add_mul,mul_assoc];unfold elmDistance;omega]
      exact mid h
    refine ⟨6*n+4,.inl rfl,?_⟩
    rw [show elmDistance (3*e) ((6*n+4)*u)=elmDistance (6*m) u by
      rw [add_mul,mul_assoc];unfold elmDistance;omega]
    exact far (by omega)
  by_cases h : u≤3*m+2
  · refine ⟨6*n+7,.inr (.inr (.inl rfl)),?_⟩
    rw [show elmDistance (3*e) ((6*n+7)*u)=elmDistance (6*m) (2*u) by
      rw [add_mul,mul_assoc];unfold elmDistance;omega]
    exact mid h
  refine ⟨6*n+8,.inr (.inr (.inr rfl)),?_⟩
  rw [show elmDistance (3*e) ((6*n+8)*u)=elmDistance (6*m) u by
    rw [add_mul,mul_assoc];unfold elmDistance;omega]
  exact far (by omega)

theorem hb_width (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (gap : g=e+4-4*bayHeight d) (large : 2*g<u) :
    e=2*bayWidth d+u ∧ HbApprox e u g (bayWidth d/u) := by
  obtain ⟨gp,_,up,slack,_,more⟩ := hb_data bad dist gap
  obtain ⟨split,k,q,m,J,A,C,a,b,T,_,term⟩ := more large
  refine ⟨split,hb_approx term ?_ gp up slack⟩
  rw [mul_comm (bayWidth d/u),add_comm _ (bayWidth d%u),Nat.mod_add_div]
  exact split

#print axioms hb_approx
#print axioms hb_width

end FiveSeedForest
