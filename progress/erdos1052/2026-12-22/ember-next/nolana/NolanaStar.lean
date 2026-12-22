import MarigoldHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ θ δ ξ η : ℤ} {f g b M : ℕ → ℤ}

theorem nolana_symm (f g : ℕ → ℤ) (n : ℕ) : ulmusStar f g n=ulmusStar g f n := by
  let h := fun i => f i*g (n-i)
  have revsum : (∑ i ∈ range (n+1), h (n-i))=∑ i ∈ range (n+1), h i := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect h (n+1)
  apply revsum.symm.trans
  unfold ulmusStar
  apply sum_congr rfl
  intro i hi
  unfold h
  rw [Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi)),mul_comm]

theorem nolana_linear (a c : ℤ) (f g h : ℕ → ℤ) (n : ℕ) :
    ulmusStar (fun i => a*f i+c*g i) h n = a*ulmusStar f h n+c*ulmusStar g h n := by
  unfold ulmusStar
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem nolana_tail (f g : ℕ → ℤ) (n : ℕ) :
    ulmusStar f g (n+1)=f 0*g (n+1)+ulmusStar (ulmusTail f) g n := by
  simpa only [ulmusTail,one_mul] using congrFun (ulmus_star_tail f g) n

theorem nolana_assoc (f g h : ℕ → ℤ) (n : ℕ) :
    ulmusStar (ulmusStar f g) h n=ulmusStar f (ulmusStar g h) n := by
  induction n generalizing f with
  | zero => simp [ulmusStar,mul_assoc]
  | succ n ih =>
    rw [nolana_tail,nolana_tail f,ulmus_star_tail,nolana_linear,ih,
      show ulmusStar f g 0=f 0*g 0 by simp [ulmusStar],nolana_tail g h n]
    ring

theorem nolana_shift {h : ℕ → ℤ} (c : ℤ) (n : ℕ)
    (zero : f 1=c*g 0) (step : ∀ i, f (i+2)=c*g (i+1)+h i) (b : ℕ → ℤ) :
    ulmusStar f b (n+2) = f 0*b (n+2)+c*ulmusStar g b (n+1)+ulmusStar h b n := by
  rw [nolana_tail,nolana_tail (ulmusTail f),nolana_tail g,
    show ulmusTail f 0=c*g 0 from zero,
    show ulmusTail (ulmusTail f)=(fun i => c*ulmusTail g i+1*h i) by
      funext i;rw [one_mul];exact step i,nolana_linear]
  ring

#print axioms nolana_symm
#print axioms nolana_linear
#print axioms nolana_tail
#print axioms nolana_assoc
#print axioms nolana_shift

end FiveSeedForest
