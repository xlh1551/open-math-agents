import CassiaTrial

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def cassiaHeight (z : ℕ) := 32801+60*(z/2)+12*(z%2)

def cassiaEntry (data i : ℕ) := (data >>> (46*i))%70368744177664

abbrev CassiaRow (start data i : ℕ) :=
  CassiaTrial (cassiaHeight (start+i)) (cassiaEntry data i / 8796093022208)
    (cassiaEntry data i % 8796093022208)

def cassiaRows (start data : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => cassiaRows start data n && decide (CassiaRow start data n)

theorem cassia_check (ok : cassiaRows a b n=true) (lt : i<n) : CassiaRow a b i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cassiaRows,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases (show i<n ∨ i=n by omega) with h|rfl
    · exact ih ok.1 h
    exact ok.2

theorem cassia_span (ok : cassiaRows a b n=true) (lo : a≤z) (hi : z<a+n) :
    ∃ k p,CassiaTrial (cassiaHeight z) k p := by
  have row := cassia_check ok (by omega : z-a<n)
  unfold CassiaRow at row
  rw [Nat.add_sub_of_le lo] at row
  exact ⟨_,_,row⟩

#print axioms cassia_check
#print axioms cassia_span

end FiveSeedForest
