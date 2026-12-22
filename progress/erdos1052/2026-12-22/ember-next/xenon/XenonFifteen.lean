import XenonCRT

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem xenon_term (e u : ℕ) :
    2+14*2^e+(2^(e/2)+xenonSign e)*2^((u+3)/2) ≡ xenonTerm e u [MOD 15] := by
  have a := xenon_period (a:=e) (b:=e%4) (by omega)
  have b := xenon_period (a:=e/2) (b:=e%8/2) (by omega)
  have c := xenon_period (a:=(u+3)/2) (b:=(u%8+3)/2) (by omega)
  exact ((a.mul_left 14).add_left 2).add ((b.add_right (xenonSign e)).mul c)

def XenonEq (e u q k : ℕ) : Prop :=
  ((e%8=1 ∨ e%8=7) ∧ 2^((u+3)/2)+q+e*k=3+2^u) ∨
  ((e%8=3 ∨ e%8=5) ∧ q+e*k=3+2^u+2^((u+3)/2))

theorem xenon_fifteen (H : PeonyLower e d j h u q) (odd : Odd e)
    (dm : d ≡ 1 [MOD 15]) (eq : XenonEq e u q k) :
    e*k ≡ xenonTerm e u [MOD 15] := by
  have aux := kalmia_partner (show KalmiaSide e d j h u q 1 from Or.inl ⟨rfl,H⟩) odd dm
  rw [mul_one] at aux
  apply Nat.ModEq.trans _ (xenon_term e u)
  unfold Nat.ModEq at aux ⊢
  rw [add_mul (2^(e/2))]
  unfold xenonSign
  rcases eq with ⟨c,eq⟩|⟨c,eq⟩
  · rw [if_pos c]
    omega
  rw [if_neg (by omega),one_mul]
  omega

#print axioms xenon_term
#print axioms xenon_fifteen

end FiveSeedForest
