import ElderEven

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem elder_cycle (pb : b=2^x) (ps : S=2^y) (odd : (x+y)%2=1)
    (aR : a+R=b) (ns : N+3*R^2+1=S) (ma : 15∣a) (mn : 15∣N) : False := by
  have rr : R ≡ b [MOD 15] := by unfold Nat.ModEq;omega
  have sr : S ≡ 3*R^2+1 [MOD 15] := by unfold Nat.ModEq;omega
  have mod := sr.trans (((rr.pow 2).mul_left 3).add_right 1)
  subst b S
  have right := (((show 2^x ≡ 2^(x%4) [MOD 15] from nerine_cycle x).pow 2).mul_left 3).add_right 1
  have left : 2^y ≡ 2^(y%4) [MOD 15] := nerine_cycle y
  have stop := left.symm.trans (mod.trans right)
  have check : ∀ i : Fin 4, ∀ j : Fin 4, (i.val+j.val)%2=1 →
      2^j.val%15≠(3*(2^i.val)^2+1)%15 := by decide +kernel
  exact check ⟨x%4,by omega⟩ ⟨y%4,by omega⟩ (by dsimp;omega) stop

theorem elder_unpack (legal : Ivy z) (pc : C=2^(i+1)) (pb : b=2^x) (ps : S=2^y)
    (lo : 2*L<C) (la : a<b) (ln : N<S) (ev : N%2=0)
    (hit : z ≡ L+C*(a+b*N) [MOD 2*C*(b*S)]) :
    15∣a ∧ 15∣N := by
  have lhs : a+b*N<b*S := by
    have bd := Nat.mul_le_mul_left b (show N+1≤S by omega)
    rw [mul_add,mul_one] at bd
    omega
  have small : L+C*(a+b*N)<2*C*(b*S) := by
    have bd := Nat.mul_le_mul_left C (show a+b*N+1≤b*S by omega)
    rw [mul_add,mul_one] at bd
    rw [mul_assoc 2]
    omega
  unfold Nat.ModEq at hit
  rw [Nat.mod_eq_of_lt small] at hit
  let Y := z/(2*C*(b*S))
  have eq : L+C*(a+b*N)+2*C*(b*S)*Y=z := by rw [←hit];exact Nat.mod_add_div _ _
  apply elder_blocks (Y := Y) legal pc pb ps lo la ln ev
  exact eq.symm.trans (by ring)

#print axioms elder_cycle
#print axioms elder_unpack

end FiveSeedForest
