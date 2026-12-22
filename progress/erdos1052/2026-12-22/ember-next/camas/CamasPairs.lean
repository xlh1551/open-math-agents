import BalsamTaylor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {V : Finset ℕ} {f : ℕ → ℤ}

theorem cm_value (few : V.card < 2^(s+1)) (size : ∀ i ∈ V, |f i|≤2^p)
    (cap : ∀ i ∈ V, i≤t) : |∑ i ∈ V, wwValue f i|≤2^(s+1+(t+p)) := by
  apply le_of_lt
  apply xm_small few
  intro i hi
  have pow : |(2:ℤ)^i|≤2^i := (abs_of_pos (by positivity)).le
  exact (crocus_prod pow (size i hi)).trans (crocus_pow (by have := cap i hi;omega))

theorem cm_dvd (f : ℕ → ℤ) (cap : ∀ i ∈ V, t≤ i) :
    (2:ℤ)^t ∣ ∑ i ∈ V, wwValue f i := by
  apply dvd_sum
  intro i hi
  exact (pow_dvd_pow _ (cap i hi)).trans (dvd_mul_right _ _)

theorem cm_pairs (few : V.card < 2^(s+1)) (size : ∀ i ∈ V, |f i|≤2^p)
    (gap : ∀ i ∈ V, ∀ j ∈ V, i+j≤k-2*T ∨ k≤ i+j) :
    ∃ Y : ℤ, |Y|≤2^(k-2*T+2*s+2*p+2) ∧
      (2:ℤ)^k ∣ (∑ i ∈ V, wwValue f i)^2-Y := by
  let P := V ×ˢ V
  let val := fun t : ℕ × ℕ => wwValue f t.1*wwValue f t.2
  let lo := fun t : ℕ × ℕ => if t.1+t.2<k then val t else 0
  have few' : P.card<2^(s+1+(s+1)) := by
    rw [pow_add]
    unfold P
    rw [card_product]
    exact Nat.mul_lt_mul_of_lt_of_lt few few
  refine ⟨∑ t ∈ P,lo t,?_,?_⟩
  · have bound : ∀ t ∈ P, |lo t|≤2^(k-2*T+(p+p)) := by
      rintro ⟨i,j⟩ h
      obtain ⟨hi,hj⟩ := mem_product.mp h
      change |if i+j<k then wwValue f i*wwValue f j else 0|≤_
      split
      · rw [show wwValue f i*wwValue f j=2^(i+j)*(f i*f j) by unfold wwValue;rw [pow_add];ring]
        have pow : |(2:ℤ)^(i+j)|≤2^(i+j) := (abs_of_pos (by positivity)).le
        exact (crocus_prod pow (crocus_prod (size i hi) (size j hj))).trans
          (crocus_pow (by have := gap i hi j hj;omega))
      rw [abs_zero]
      positivity
    exact (xm_small few' bound).le.trans (crocus_pow (by omega))
  have eq : (∑ i ∈ V, wwValue f i)^2=∑ t ∈ P, val t := by
    unfold P val
    rw [sq,sum_product]
    simp only [←mul_sum,←sum_mul]
  rw [eq,←sum_sub_distrib]
  apply dvd_sum
  rintro ⟨i,j⟩ h
  change (2:ℤ)^k ∣ wwValue f i*wwValue f j-(if i+j<k then wwValue f i*wwValue f j else 0)
  split
  · rw [sub_self];exact dvd_zero _
  rw [sub_zero]
  apply (pow_dvd_pow _ (by omega : k≤ i+j)).trans
  rw [pow_add]
  exact mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _)

#print axioms cm_value
#print axioms cm_dvd
#print axioms cm_pairs

end FiveSeedForest
