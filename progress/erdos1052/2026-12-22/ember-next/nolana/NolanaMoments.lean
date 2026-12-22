import NolanaEuler

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ θ δ ξ η : ℤ} {f g b M : ℕ → ℤ}

theorem nolana_square (α θ γ : ℤ) (n : ℕ) :
    let b := ulmusCoeff α θ γ
    let M := ulmusStar b b
    M (n+2)=b (n+2)-α*M (n+1)+γ*ulmusStar M b n-θ*M n := by
  intro b M
  have step := nolana_shift (f:=b) (g:=b) (h:=fun i => γ*M i + (-θ)*b i)
    (-α) n (by unfold b;rw [ulmus_one,ulmus_zero,mul_one]) (fun i => ulmus_coeff α θ γ i) b
  rw [show b 0=1 from ulmus_zero _ _ _,nolana_linear] at step
  unfold M at *
  linear_combination step

theorem nolana_weight (α θ γ : ℤ) (n : ℕ) :
    let b := ulmusCoeff α θ γ
    let M := ulmusStar b b
    3*((n:ℤ)+2)*M (n+2) =
       -3*α*(n+3)*M (n+1)+4*γ*(n+3)*ulmusStar M b n-3*θ*(n+4)*M n := by
  intro b M
  let add := fun (f : ℕ → ℤ) (c : ℤ) => fun i => 1*nolanaE f i + c*f i
  have head : nolanaE b 1=(-α)*add b 1 0 := by
    simp [nolanaE,b,ulmus_one,ulmus_zero,add]
  have recu (i : ℕ) : nolanaE b (i+2)=(-α)*add b 1 (i+1)+
      (γ*add M 2 i+(-θ)*add b 2 i) := by
    have eq : b (i+2)= -α*b (i+1)+(γ*M i+(-θ)*b i) := ulmus_coeff α θ γ i
    unfold add nolanaE
    rw [eq]
    push_cast
    ring
  have step := nolana_shift (f:=nolanaE b) (g:=add b 1)
    (h:=fun i => γ*add M 2 i+(-θ)*add b 2 i) (-α) n head recu b
  unfold add at step
  rw [show nolanaE b 0=0 by simp [nolanaE],nolana_linear,nolana_linear,
    nolana_linear,nolana_linear] at step
  have e2 := nolana_double b (n+2)
  have e1 := nolana_double b (n+1)
  have e0 := nolana_double b n
  have t := nolana_triple b n
  dsimp only at t
  push_cast at e2 e1
  unfold M at *
  linear_combination 6*step-3*e2-3*α*e1-3*θ*e0+2*γ*t

#print axioms nolana_square
#print axioms nolana_weight

end FiveSeedForest
