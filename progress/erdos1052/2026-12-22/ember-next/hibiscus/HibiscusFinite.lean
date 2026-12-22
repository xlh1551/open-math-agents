import HibiscusRanges

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_all (ap : 2≤a) (bound : a≤308) : hibiscusLine a (hibiscusLen a)=true := by
  by_cases h44 : a≤44
  · exact hibiscus_line hibiscus_start (by omega) h44
  by_cases h59 : a≤59
  · exact hibiscus_line hibiscus_through59 (by omega) (by omega)
  by_cases h60 : a≤60
  · exact hibiscus_line hibiscus_through60 (by omega) (by omega)
  by_cases h140 : a≤140
  · exact hibiscus_line hibiscus_through140 (by omega) (by omega)
  by_cases h208 : a≤208
  · exact hibiscus_line hibiscus_through208 (by omega) (by omega)
  by_cases h264 : a≤264
  · exact hibiscus_line hibiscus_through264 (by omega) (by omega)
  exact hibiscus_line hibiscus_through308 (by omega) (by omega)

theorem hibiscus_row (ok : hibiscusLine a n=true) (lt : i<n) :
    hibiscusRow a (hibiscusGap a i)=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [hibiscusLine,Bool.and_eq_true] at ok
    rcases (show i<n ∨ i=n by omega) with h|rfl
    · exact ih ok.1 h
    exact ok.2

theorem hibiscus_finite {δ : ℕ} (ap : 2≤a) (bound : a≤308) (lt : u<4*a)
    (large : 44<a → a<u ∧ 2*(u-a)≤a)
    (same : hibiscusH a u=h) (test : HibiscusCheck a u h)
    (odd : Odd δ) (cap : δ<2^(a+2-h)) (dv : 2^a+δ∣2^(2*a+u)+1) : False := by
  have line := hibiscus_all ap bound
  have ha : h≤a+1 := test.2.2.1
  have ou : u%2=1 := test.2.2.2.2.1
  obtain ⟨i,ii,eq⟩ : ∃i,i<hibiscusLen a ∧ hibiscusGap a i=u := by
    unfold hibiscusLen hibiscusGap
    by_cases low : a≤44
    · exact ⟨u/2,by rw [if_pos low];omega,by rw [if_pos low];omega⟩
    have := large (by omega)
    exact ⟨u-a-1,by rw [if_neg low];omega,by rw [if_neg low];omega⟩
  have row := hibiscus_row line ii
  have small : a≤44 ∨ a≤4*(a+2-h) := by
    by_cases easy : a≤44
    · exact Or.inl easy
    obtain ⟨au,near⟩ := large (by omega)
    right
    exact test.2.2.2.2.2.2.2.2.2.2.2.1 au (by omega)
  rw [eq] at row
  unfold hibiscusRow at row
  dsimp only at row
  rw [same,if_pos ou,if_pos test.2.2.2.1,if_pos test.2.2.2.2.2.2.2.2.2.2.1,
    if_pos test.2.2.2.2.2.2.2.1,if_pos small,if_pos test] at row
  obtain ⟨b,rfl⟩ := odd
  rw [show a+2-h=a+1-h+1 by omega,pow_succ] at cap
  exact hibiscus_block row (Nat.zero_le b) (by omega) dv

#print axioms hibiscus_all
#print axioms hibiscus_row
#print axioms hibiscus_finite

end FiveSeedForest
