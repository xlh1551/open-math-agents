import AnisePair

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def anisePairs (X g : ℕ) : Finset (ℕ × (Σ _d : ℕ, ℕ)) :=
  Icc 1 X ×ˢ (zephyrDivisors (X^2) g).sigma (fun d => d.divisors)

def aniseDecode (p : ℕ × (Σ _d : ℕ, ℕ)) : ℕ × ℕ :=
  (p.1*p.2.2,p.1*(p.2.1/p.2.2))

theorem anise_pairs_cover (X g : ℕ) :
    zephyrDivisors X g ×ˢ zephyrDivisors X g ⊆ (anisePairs X g).image aniseDecode := by
  rintro ⟨a,b⟩ h
  obtain ⟨ha,hb⟩ := mem_product.mp h
  obtain ⟨k,hk,d,hd,x,hx,eq⟩ := anise_ordered ha hb
  exact mem_image.mpr ⟨(k,⟨d,x⟩),mem_product.mpr ⟨hk,mem_sigma.mpr ⟨hd,hx⟩⟩,eq⟩

theorem anise_pairs_weight (k : ℕ) (hx : x∈d.divisors) :
    (1:ℚ)/((k*x:ℕ):ℚ) * (1/((k*(d/x):ℕ):ℚ)) = 1/(k:ℚ)^2*(1/d) := by
  rw [div_mul_div_comm,←Nat.cast_mul,show k*x*(k*(d/x))=k^2*d from
    calc k*x*(k*(d/x)) = k^2*(x*(d/x)) := by ring
         _ = _ := by rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hx).1]]
  rw [Nat.cast_mul,Nat.cast_pow,div_mul_div_comm]

#print axioms anise_pairs_cover
#print axioms anise_pairs_weight

end FiveSeedForest
