import XimeniaCross

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {S B E : Finset ℕ} {f : ℕ → ℤ} {a b c : ℤ}

theorem xm_exclude (bs : B⊆S) (es : E⊆S) (apart : ∀ i ∈ B, i ∉ E)
    (bn : B.Nonempty) (en : E.Nonempty) (nz : WwNonzero S (wwValue f))
    (low : 0<x) (free : ∀ i ∈ S, ¬(x≤ i ∧ i<y))
    (cuts : ∀ i ∈ S, ∀ j ∈ S, (x≤ i+j ∧ i+j<y) ↔ (i ∈ B ∧ j ∈ E) ∨ (i ∈ E ∧ j ∈ B))
    (small : S.card<2^(s+1)) (an : a≠0) (constant : |c|≤2^n)
    (single : ∀ i ∈ S, |b*f i|≤2^n) (pair : ∀ i ∈ S, ∀ j ∈ S, |a*f i*f j|≤2^n)
    (dvd : (2:ℤ)^L ∣ a*(∑ i ∈ S, wwValue f i)^2+b*(∑ i ∈ S, wwValue f i)+c)
    (size : R=2*s+6+n) (wide : x+R≤y) (stop : y≤L)
    (gap : ∀ i ∈ S, ∀ j ∈ S, x≤ i+j → i+j<y → x+R≤ i+j ∧ i+j+R≤y) :
    False := by
  rw [←xm_total] at dvd
  have hz : ∀ t ∈ xmTerms S, x≤xmPlace t → xmPlace t<y →
      x+(2*s+6+n)≤xmPlace t ∧ xmPlace t+(2*s+6+n)≤y := by
    intro t ht le lt
    rw [←size]
    rcases t with _|i|⟨i,j⟩
    · simp only [xmPlace] at le
      omega
    · simp only [xmTerms,inr_mem_disjSum,inl_mem_disjSum] at ht
      exact (free _ ht ⟨le,lt⟩).elim
    simp only [xmTerms,inr_mem_disjSum,mem_product] at ht
    exact gap i ht.1 j ht.2 le lt
  have ord := fun t (_ : t ∈ xmTerms S) => xm_order a b c f t
  have hit := xm_band (xm_count small) (by omega : x+(2*s+6+n)≤y) stop dvd
    (xm_size constant single pair) ord hz
  rw [xm_cross bs es apart low free cuts] at hit
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide : (2:ℤ)≠0) an)
    (nz B bs bn)) (nz E es en)) hit

#print axioms xm_exclude

end FiveSeedForest
