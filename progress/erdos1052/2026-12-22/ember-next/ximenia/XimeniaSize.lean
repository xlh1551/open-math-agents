import XimeniaTerms

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {S : Finset ℕ} {a b c : ℤ} {f : ℕ → ℤ}

theorem xm_size (constant : |c|≤2^n)
    (single : ∀ i ∈ S, |b*f i|≤2^n) (pair : ∀ i ∈ S, ∀ j ∈ S, |a*f i*f j|≤2^n)
    (t : XmTag) (mem : t ∈ xmTerms S) :
    |xmTerm a b c (wwValue f) t|≤2^(xmPlace t+n) := by
  rcases t with _|i|⟨i,j⟩
  · simpa only [xmTerm,xmPlace,zero_add] using constant
  · simp only [xmTerms,inr_mem_disjSum,inl_mem_disjSum] at mem
    simp only [xmPlace,xmTerm,wwValue,mul_left_comm b (2^i)]
    exact crocus_prod (abs_of_pos (by positivity : (0:ℤ)<2^i)).le (single i mem)
  simp only [xmTerms,inr_mem_disjSum,mem_product] at mem
  simp only [xmPlace,xmTerm,wwValue]
  rw [show a*(2^i*f i)*(2^j*f j)=2^(i+j)*(a*f i*f j) by rw [pow_add];ring]
  exact crocus_prod (abs_of_pos (by positivity : (0:ℤ)<2^(i+j))).le (pair i mem.1 j mem.2)

theorem xm_order (a b c : ℤ) (f : ℕ → ℤ) (t : XmTag) :
    (2:ℤ)^(xmPlace t)∣xmTerm a b c (wwValue f) t := by
  rcases t with _|i|⟨i,j⟩
  · simp [xmTerm,xmPlace]
  · simp only [xmPlace,xmTerm,wwValue]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  simp only [xmPlace,xmTerm,wwValue,pow_add]
  exact mul_dvd_mul (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)

#print axioms xm_size
#print axioms xm_order

end FiveSeedForest
