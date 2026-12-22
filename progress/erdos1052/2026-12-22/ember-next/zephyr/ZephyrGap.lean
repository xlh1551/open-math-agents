import ZephyrTransfer

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def zephyrExponents (N M g : ℕ) : Finset ℕ := by
  classical
  exact (Icc (M+1) N).filter fun e => ZephyrWitness e g

noncomputable def zephyrMassSum (D g : ℕ) : ℚ := ∑ b∈zephyrDivisors D g, zephyrMass b

theorem zephyr_per_gap (big : 256≤D) (size : D^4≤N)
    (hi : 4*D+g≤M) (large : 256*D^4*g≤M) :
    ((zephyrExponents N M g).card:ℚ)*zephyrMassSum D g≤2*N := by
  have sub : zephyrExponents N M g⊆(zephyrSurvivors N D g).image
      (fun x => 4*(x+1)+g-4) := by
    intro e he
    obtain ⟨range,hit⟩ := mem_filter.mp he
    obtain ⟨lo,le⟩ := mem_Icc.mp range
    exact zephyr_transfer hit big (by omega) (by omega) le
  have le : ((zephyrExponents N M g).card:ℚ)≤(zephyrSurvivors N D g).card := by
    exact_mod_cast (card_le_card sub).trans card_image_le
  have nonneg : 0≤zephyrMassSum D g := by
    unfold zephyrMassSum
    exact sum_nonneg fun _ _ => by unfold zephyrMass;positivity
  exact (mul_le_mul_of_nonneg_right le nonneg).trans (zephyr_sieve (by omega) size g)

theorem zephyr_weighted (big : 256≤D) (size : D^4≤N)
    (hi : 4*D+g≤M) (large : 256*D^4*g≤M)
    {r a : ℚ} (ar : 0≤a) (lower : r≤a*zephyrMassSum D g) :
    r*(zephyrExponents N M g).card≤2*N*a := by
  have le := mul_le_mul_of_nonneg_right lower
    (show (0:ℚ)≤(zephyrExponents N M g).card by positivity)
  exact le.trans (by
    rw [show a*zephyrMassSum D g*(zephyrExponents N M g).card=
      ((zephyrExponents N M g).card:ℚ)*zephyrMassSum D g*a by ring]
    exact mul_le_mul_of_nonneg_right (zephyr_per_gap big size hi large) ar)

#print axioms zephyr_per_gap
#print axioms zephyr_weighted

end FiveSeedForest
