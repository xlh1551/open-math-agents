import VervainFactor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem vervain_cover (jp : 0<j) (cap : N≤(2^b)^j) :
    b*(umberCover N b).card≤2^j*N := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jp.ne'
  apply (Nat.mul_le_mul_left _ (card_biUnion_le (s:=umberSet N b)
    (t:=fun z => (umberPrimes (N/z) b).image (z*·)))).trans
  rw [mul_sum]
  calc
    _ ≤ ∑z∈umberSet N b,2*(N/z) := by
      apply sum_le_sum
      intro z _
      exact (Nat.mul_le_mul_left _ card_image_le).trans (umber_primes _ _)
    _ = 2*∑z∈umberSet N b,N/z := (mul_sum _ _ _).symm
    _ ≤ 2*(2^i*N) := Nat.mul_le_mul_left _ (umber_sum (j:=i) cap)
    _ = _ := by rw [pow_succ'];ring


theorem vervain_union (jp : 0<j) (cap : N≤(2^b)^j) (small : t*M≤N)
    (tb : t<j*b) {E : Finset ℕ}
    (sub : E⊆Icc 1 M ∪ umberCover N b) : t*E.card≤(1+j*2^j)*N := by
  have step := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Icc,show M+1-1=M by omega] at step
  calc
    _ ≤ t*(M+(umberCover N b).card) := Nat.mul_le_mul_left _ step
    _ = t*M+t*(umberCover N b).card := by ring
    _ ≤ N+j*b*(umberCover N b).card := Nat.add_le_add small (Nat.mul_le_mul_right _ tb.le)
    _ = N+j*(b*(umberCover N b).card) := by ring
    _ ≤ N+j*(2^j*N) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (vervain_cover jp cap)) _
    _ = _ := by ring

#print axioms vervain_cover
#print axioms vervain_union

end FiveSeedForest
