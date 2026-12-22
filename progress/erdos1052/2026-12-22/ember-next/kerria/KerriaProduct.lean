import KerriaGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def kerriaQ (y : ℕ) : ℕ := ∏ p ∈ range (y+1) with p.Prime ∧ p%4=3, p

theorem kerria_dvd (pp : p.Prime) (phase : p%4=3) (small : p≤y) :
    p∣kerriaQ y := by
  unfold kerriaQ
  exact dvd_prod_of_mem id (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le small),pp,phase⟩)

theorem kerria_product (y : ℕ) : kerriaQ y ∣ primorial y := by
  unfold kerriaQ primorial
  apply prod_dvd_prod_of_subset
  intro p hp
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩

theorem kerria_bound (y : ℕ) : kerriaQ y ≤ 4^y :=
  (Nat.le_of_dvd (primorial_pos y) (kerria_product y)).trans (primorial_le_four_pow y)

theorem kerria_pos (y : ℕ) : 0<kerriaQ y := by
  unfold kerriaQ
  exact prod_pos fun _ hp => (mem_filter.mp hp).2.1.pos

theorem kerria_scale (qle : q≤4^y) (kle : k≤32768*4^y) (small : t<16) :
    16*q*k+t<2^(4*y+20) := by
  have cmp := Nat.mul_le_mul qle kle
  rw [mul_left_comm (4^y) 32768,←pow_add,show (4:ℕ)=2^2 by decide,←pow_mul,show 2*(y+y)=4*y by omega] at cmp
  have vp : 0<2^(4*y) := by positivity
  rw [mul_assoc,pow_add]
  omega

#print axioms kerria_dvd
#print axioms kerria_product
#print axioms kerria_bound
#print axioms kerria_pos
#print axioms kerria_scale

end FiveSeedForest
