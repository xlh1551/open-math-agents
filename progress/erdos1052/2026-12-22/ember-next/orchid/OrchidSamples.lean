import OrchidStrip

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def orchidSamples (n : ℕ) :=
  ((range 13) ×ˢ wattleAll (n+12)).image fun c => (c.2/2^c.1)%2^n

theorem orchid_sample (H : WattlePath p) (n i : ℕ) : (p-1)/2^i%2^n∈orchidSamples n := by
  obtain ⟨y,l,path,le,eq⟩ := orchid_strip H i
  refine mem_image.mpr ⟨(l,(y-1)%2^(n+12)),
    mem_product.mpr ⟨mem_range.mpr (by omega),wattle_all_mem path _⟩,?_⟩
  dsimp only
  rw [eq]
  have cut (t : ℕ) : (t%2^(l+n))/2^l=t/2^l%2^n := by
    have pos : 0<2^l := by positivity
    rw [pow_add,Nat.mod_mul,Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt (Nat.mod_lt _ pos),zero_add]
  rw [←cut,←cut (y-1),Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show l+n≤n+12 by omega))]

theorem orchid_sample_count (n : ℕ) :
    (orchidSamples n).card^38≤(13*60)^38*(2^(n+12))^15 := by
  have bd : (orchidSamples n).card≤13*(wattleAll (n+12)).card := by
    unfold orchidSamples
    apply card_image_le.trans
    rw [card_product,card_range]
  have a : 89^(n+12)*(orchidSamples n).card≤13*(60*117^(n+12)) := (Nat.mul_le_mul_left (89^(n+12)) bd).trans
    (by rw [mul_left_comm];exact Nat.mul_le_mul_left 13 (wattle_all_count (n+12)))
  rw [←mul_assoc 13] at a
  have step : (117:ℕ)^38≤89^38*2^15 := by decide
  have cap := Nat.pow_le_pow_left a 38
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,mul_comm (n+12) 38,pow_mul,pow_mul] at cap
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(89^38)^(n+12))
  apply cap.trans
  apply (Nat.mul_le_mul_left ((13*60)^38) (Nat.pow_le_pow_left step (n+12))).trans
  rw [mul_pow (89^38:ℕ) (2^15),←pow_mul (2:ℕ) 15 (n+12),mul_comm 15 (n+12),pow_mul (2:ℕ) (n+12)]
  exact le_of_eq (by ring)

#print axioms orchid_sample
#print axioms orchid_sample_count

end FiveSeedForest
