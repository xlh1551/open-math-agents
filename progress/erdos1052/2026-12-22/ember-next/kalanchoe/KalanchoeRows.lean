import KalanchoeTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def KaRow (j u n : ℕ) : Prop :=
  let x := kaX j u n
  let w := kaW j u n
  let z := kaZ j u n w
  let m := (u+4-w)%4
  let t := kaT z x m
  (kaT x z w*x^2)%15≠1 ∧
  ((t*z^2)%15=1 → j=3 ∧ n%6=5 ∧ ((m=3 ∧ t=4) ∨ (m=1 ∧ t=1)))

instance (j u n : ℕ) : Decidable (KaRow j u n) := by unfold KaRow;infer_instance

theorem ka_row : ∀ j<4, ∀ u<4, u%2=1 → ∀ n<24, KaRow j u n := by
  decide +kernel

theorem ka_w (form : j=n*u+w) :
    w%4=kaW (j%4) (u%4) (n%24) := by
  have val : n%4=n%24%4 := by omega
  have red : n*u%4=(n%24)*(u%4)%4 := by
    conv => lhs; rw [Nat.mul_mod,val]
    conv => rhs; rw [Nat.mul_mod, Nat.mod_mod]
  have low := Nat.mul_le_mul (show n%24≤23 by omega) (show u%4≤3 by omega)
  norm_num at low
  unfold kaW
  omega

theorem ka_cycle (n : ℕ) : 2^n ≡ 2^(n%4) [MOD 15] := nerine_cycle n

theorem ka_unit (n : ℕ) : 2^n*2^(4-n%4) ≡ 1 [MOD 15] := by
  apply Nat.ModEq.trans ((ka_cycle n).mul_right _)
  rw [←pow_add,show n%4+(4-n%4)=4 by omega]
  decide

#print axioms ka_row
#print axioms ka_w
#print axioms ka_cycle
#print axioms ka_unit

end FiveSeedForest
