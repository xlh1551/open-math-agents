import TarragonBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

def ulmusTail (f : ℕ → ℤ) : ℕ → ℤ := fun i => f (i+1)

def ulmusEval (η : ℤ) : ℕ → (ℕ → ℤ) → ℤ
  | 0,_ => 0
  | n+1,f => f 0 + η*ulmusEval η n (ulmusTail f)

def ulmusStar (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ range (n+1), f i*g (n-i)

theorem ulmus_next (η : ℤ) (n : ℕ) (f : ℕ → ℤ) :
    ulmusEval η (n+1) f=f 0+η*ulmusEval η n (ulmusTail f) := rfl

theorem ulmus_linear (η α β : ℤ) (n : ℕ) (f g : ℕ → ℤ) :
    ulmusEval η n (fun i => α*f i + β*g i)=α*ulmusEval η n f + β*ulmusEval η n g := by
  induction n generalizing f g with
  | zero => simp [ulmusEval]
  | succ n ih =>
    rw [ulmusEval,ulmus_next η n f,ulmus_next η n g]
    rw [show ulmusTail (fun i => α*f i + β*g i)=
      (fun i => α*ulmusTail f i + β*ulmusTail g i) by rfl,ih]
    ring

theorem ulmus_raise (dv : ξ∣η) (md : α ≡ β [ZMOD ξ^n]) :
    η*α ≡ η*β [ZMOD ξ^(n+1)] := by
  rw [pow_succ']
  exact (md.mul_left' (c:=η)).of_dvd (mul_dvd_mul dv (dvd_refl _))

theorem ulmus_cut (dv : ξ∣η) (n : ℕ) (f : ℕ → ℤ) :
    ulmusEval η (n+1) f ≡ ulmusEval η n f [ZMOD ξ^n] := by
  induction n generalizing f with
  | zero => rw [pow_zero,Int.modEq_iff_dvd];exact one_dvd _
  | succ n ih =>
    rw [ulmusEval,ulmus_next η n f]
    exact (ulmus_raise dv (ih (ulmusTail f))).add_left _

#print axioms ulmus_next
#print axioms ulmus_linear
#print axioms ulmus_raise
#print axioms ulmus_cut

end FiveSeedForest
