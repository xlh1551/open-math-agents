import YaconOrder

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

section
variable {S : Finset ℕ} {a b c : ℤ} {f : ℕ → ℤ}

theorem ya_prefix (few : S.card < 2^(s+1)) (past : ∀ i ∈ S, i<H)
    (gap : ∀ i ∈ S, ∀ j ∈ S, ¬(H+T≤ i+j ∧ i+j<H+3*T))
    (constant : |c|≤2^n)
    (single : ∀ i ∈ S, |b*f i|≤2^n) (pair : ∀ i ∈ S, ∀ j ∈ S, |a*f i*f j|≤2^n)
    (large : 2*s+6+n≤R) :
    ∃ Y : ℤ, |Y|≤2^(H+T+R) ∧ (2:ℤ)^(H+3*T) ∣
      (a*(∑ i ∈ S, wwValue f i)^2+b*(∑ i ∈ S, wwValue f i)+c)-Y := by
  let val := xmTerm a b c (wwValue f)
  let lo := fun t => if xmPlace t<H+T then val t else 0
  refine ⟨∑ t ∈ xmTerms S, lo t,?_,?_⟩
  · have cap : ∀ t ∈ xmTerms S, |lo t|≤2^(H+T+n) := by
      intro t ht
      by_cases small : xmPlace t<H+T
      · simp only [lo,if_pos small,val]
        exact (xm_size constant single pair t ht).trans (crocus_pow (by omega))
      simp only [lo,if_neg small,abs_zero]
      positivity
    exact (xm_small (xm_count few) cap).le.trans (crocus_pow (by omega))
  rw [←xm_total,←sum_sub_distrib]
  apply Finset.dvd_sum
  intro t ht
  by_cases small : xmPlace t<H+T
  · simp [lo,val,small]
  have big : H+3*T≤xmPlace t := by
    rcases t with _|i|⟨i,j⟩
    · simp only [xmPlace] at small
      omega
    · simp only [xmTerms,inr_mem_disjSum,inl_mem_disjSum] at ht
      simp only [xmPlace] at small
      have := past i ht
      omega
    simp only [xmTerms,inr_mem_disjSum,mem_product] at ht
    simp only [xmPlace] at small ⊢
    have := gap i ht.1 j ht.2
    omega
  simp only [lo,if_neg small,sub_zero]
  exact (pow_dvd_pow _ big).trans (xm_order _ _ _ _ _)
end

variable {S : Finset ℕ} {f : ℕ → ℤ} {W D C : ℤ}

def yaPrev (S : Finset ℕ) (H : ℕ) := S.filter (· < H)

def yaNext (S : Finset ℕ) (H T : ℕ) := S.filter fun i => H≤ i ∧ i<H+T

theorem ya_split (stop : H+3*T≤L)
    (rep : (2:ℤ)^L ∣ W*D-(C+∑ i ∈ S, wwValue f i))
    (gap : ∀ i ∈ S, ¬(H+T≤ i ∧ i<H+3*T)) :
    (2:ℤ)^(H+3*T) ∣ W*D-(C+((∑ i ∈ yaPrev S H, wwValue f i)+
      (∑ i ∈ yaNext S H T, wwValue f i))) := by
  have rem : (2:ℤ)^(H+3*T) ∣ ∑ i ∈ S, (wwValue f i -
      ((if i<H then wwValue f i else 0)+(if H≤ i ∧ i<H+T then wwValue f i else 0))) := by
    apply dvd_sum
    intro i hi
    have := gap i hi
    by_cases a : i<H
    · simp [a,not_le_of_gt a]
    by_cases b : i<H+T
    · simp [a,b,le_of_not_gt a]
    simp only [if_neg a,if_neg (by omega : ¬(H≤ i ∧ i<H+T)),add_zero,sub_zero]
    exact (pow_dvd_pow (2:ℤ) (by omega : H+3*T≤ i)).trans (dvd_mul_right _ _)
  rw [sum_sub_distrib,sum_add_distrib,←sum_filter,←sum_filter] at rem
  have h := dvd_add ((pow_dvd_pow (2:ℤ) stop).trans rep) rem
  unfold yaPrev yaNext
  convert h using 1 <;> try rfl
  ring

theorem ya_block (few : S.card<2^(s+1)) (size : ∀ i ∈ S, |f i|≤2^p) (H T : ℕ) :
    let B := ∑ i ∈ yaNext S H T, wwValue f i
    (2:ℤ)^H ∣ B ∧ |B|≤2^(s+1+(H+T+p)) := by
  constructor
  · apply dvd_sum
    intro i hi
    exact (pow_dvd_pow (2:ℤ) (mem_filter.mp hi).2.1).trans (dvd_mul_right _ _)
  have sub : yaNext S H T⊆S := filter_subset _ _
  apply le_of_lt
  apply xm_small ((card_le_card sub).trans_lt few)
  intro i hi
  have le : i < H+T := (mem_filter.mp hi).2.2
  have pow : |(2:ℤ)^i|≤2^i := (abs_of_pos (by positivity)).le
  exact (crocus_prod pow (size i (sub hi))).trans (crocus_pow (by omega))

#print axioms ya_prefix
#print axioms ya_split
#print axioms ya_block

end FiveSeedForest
