import VerbascumWide

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P : ℕ}

theorem vb_combine (D : Waterlily d j h m q) (wm : m=w+2)
    (phase : QmPhase w q) (oq : q%2=1) (sv : q%7≠0)
    (top : 2^m<(2^m-q)^2) (bot : 2^w<(q-2^w)^2) (am : A+1=2^(a+1))
    (H : Urena Y X w q P M E) (lo : A*X≤2^a*Y) (run : 2^b*(2^a*Y-A*X)≤X)
    (no : w+2<2*b) :
    2*a<w ∧ 4≤a ∧ a%2=0 ∧ q ≡ 3*2^w [MOD 15] := by
  have scale : 2^m=4*2^w := by rw [wm,pow_add,mul_comm];rfl
  have upper := D.upper
  rw [scale] at top upper
  have width := urena_width H am lo upper top
  by_cases zero : a=0
  · have one : A=1 := by rw [zero] at am;omega
    rw [zero,one] at lo run
    simp only [one_mul,pow_zero] at lo run
    exact ((not_lt_of_ge (vb_zero H lo run bot)) no).elim
  by_cases wide : 2*a<w
  · exact ⟨wide,(vb_wide D wm phase oq sv (by omega) wide am H lo run).2.2 no⟩
  rcases (by omega : w=2*a ∨ 2*a=w+1) with edge|edge
  · have := vb_edge oq edge am H lo run
    omega
  have := vb_half D wm edge am H lo run
  omega

#print axioms vb_combine

end FiveSeedForest
