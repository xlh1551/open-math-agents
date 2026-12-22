import HelleboreData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {J : ℕ}

theorem hb_table (H : HbTerminal u g q n w m J A C a b T)
    (split : e=2*(n*u+w)+u) :
    J*u≤(e+u)*g ∧ (J+2*((n+1)*g))*u≤(2*e+u)*g ∧
    2*((n+1)*g)*u≤(e+u)*g ∧ (u≤4*m → (J+2*((n+1)*g)+4*m+2)*u≤(4*e+u)*g) := by
  have half := Nat.mul_le_mul_right g H.half
  have small := Nat.mul_le_mul_right u (show m+1≤(n+1)*g from H.small)
  have eg := congrArg (· *g) split
  rcases H.side with ⟨eq,h⟩|⟨eq,h⟩
  · subst w J
    refine ⟨?_,?_,?_,fun middle => ?_⟩
    · nlinarith only [eg,half,Nat.zero_le (m*g)]
    · nlinarith only [eg,Nat.zero_le (m*g)]
    · nlinarith only [eg,Nat.zero_le (m*g)]
    nlinarith only [eg,small,Nat.mul_le_mul_right g middle,Nat.zero_le u]
  subst J
  have hit := congrArg (· *g) eq
  refine ⟨?_,?_,?_,fun _ => ?_⟩ <;>
    nlinarith only [hit,eg,small,Nat.zero_le (m*g),half,Nat.zero_le u]

theorem hb_near (H : HbTerminal u g q n w m J A C a b T)
    (split : e=2*(n*u+w)+u) (gp : 3≤g) (up : 0<u) (slack : u*g<hbSlack e u g) :
    (u≤3*m+2 → u*elmDistance (6*m) (2*u)<2*hbSlack e u g) ∧
    (3*m+3≤u → u*elmDistance (6*m) u<2*hbSlack e u g) := by
  obtain ⟨ju,fu,su,_⟩ := hb_table H split
  have ug := Nat.mul_le_mul_left u gp
  have eq : hbSlack e u g+2*u^2=(3*e+2*u)*g := by
    unfold hbSlack at *
    omega
  have scale (x y : ℕ) : u*elmDistance x y=elmDistance (u*x) (u*y) := by
    unfold elmDistance
    rw [mul_add,Nat.mul_sub,Nat.mul_sub]
  constructor
  · intro mid
    rw [scale]
    have one := Nat.mul_le_mul_left u mid
    have two := Nat.mul_lt_mul_of_pos_right H.small up
    have p : u*(6*m)<u*(2*u)+2*hbSlack e u g := by
      nlinarith only [su,two,eq,slack,ug,up]
    have r : u*(2*u)<u*(6*m)+2*hbSlack e u g := by
      nlinarith only [one,slack,ug]
    unfold elmDistance
    omega
  intro far
  rw [scale]
  have lower : u+4≤2*m+J := by have := H.one;have := H.grade;omega
  have p : u*u<u*(6*m)+2*hbSlack e u g := by
    nlinarith only [Nat.mul_le_mul_right u lower,ju,eq,slack,up]
  have r : u*(6*m)<u*u+2*hbSlack e u g := by
    by_cases large : 3≤m
    · have aux := Nat.mul_lt_mul_of_pos_right (H.far large far) up
      nlinarith only [aux,fu,eq,ug,up]
    have tiny : 6*m≤u+3 := by omega
    nlinarith only [Nat.mul_le_mul_left u tiny,slack,ug]
  unfold elmDistance
  omega

#print axioms hb_table
#print axioms hb_near

end FiveSeedForest
