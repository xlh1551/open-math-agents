import XimeniaBand

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

abbrev XmTag := Unit ⊕ (ℕ ⊕ ℕ × ℕ)

def xmTerms (S : Finset ℕ) : Finset XmTag :=
  ({()} : Finset Unit).disjSum (S.disjSum (S ×ˢ S))

def xmPlace : XmTag → ℕ
  | .inl _ => 0
  | .inr (.inl i) => i
  | .inr (.inr (i,j)) => i+j

def xmTerm (a b c : ℤ) (f : ℕ → ℤ) : XmTag → ℤ
  | .inl _ => c
  | .inr (.inl i) => b*f i
  | .inr (.inr (i,j)) => a*f i*f j

theorem xm_total (S : Finset ℕ) (a b c : ℤ) (f : ℕ → ℤ) :
    ∑ i ∈ xmTerms S, xmTerm a b c f i =
      a*(∑ i ∈ S, f i)^2+b*(∑ i ∈ S, f i)+c := by
  simp only [xmTerms,sum_disjSum,sum_singleton,xmTerm,sum_product,←mul_sum]
  rw [←sum_mul,←mul_sum]
  ring

theorem xm_count {S : Finset ℕ} (le : S.card<2^(s+1)) :
    (xmTerms S).card<2^(2*s+6) := by
  have small : S.card+1≤2^(s+1) := le
  have hi : (S.card+1)^2≤2^(2*s+2) := by
    rw [show 2*s+2=(s+1)*2 by omega,pow_mul]
    exact Nat.pow_le_pow_left small 2
  have lt := Nat.pow_lt_pow_right (by decide : 1<2) (by omega : 2*s+2<2*s+6)
  simp only [xmTerms,card_disjSum,card_singleton,card_product]
  nlinarith only [hi,lt,Nat.zero_le S.card]

#print axioms xm_total
#print axioms xm_count

end FiveSeedForest
