import AcrocliniumRadius

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem acr_bits (rp : 0 < r) (scale : AcrScale m t C u c)
    (cost : (1+2*2^k*2^m+(2^k)^2)*P^m<2^A)
    (width : acrR m t (2^k) C (2^((u+1)/2)) Z≤P*2^v)
    (bits : m*v+A≤Nat.log 2 r+m*c) : AcrTest m t k r Z C u c := by
  refine ⟨scale,?_⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left width m))
    (abt_bits rp cost (le_refl (2^v)) bits)

theorem acr_window (rp : 0 < r) (even : 2∣elmDistance m t)
    (costL : (1+2*2^k*2^m+(2^k)^2)*P^m<2^A)
    (costU : (1+2*2^k*2^m+(2^k)^2)*Q^m<2^E)
    (below : acrR m t (2^k) 1 (2^((u+1)/2)) Z≤P*2^((u+1)/2))
    (either : acrR m t (2^k) (zphC e j u) (2^((u+1)/2)) Z≤Q*2^u)
    (win : (2*j≤e ∧ m*((u+1)/2)+A≤Nat.log 2 r) ∨ m*u+E≤Nat.log 2 r ∨
      (e<2*j ∧ 7≤u ∧ m*u+E≤Nat.log 2 r+m*3)) :
    ∃ c, AcrTest m t k r Z (zphC e j u) u c := by
  rcases win with ⟨low,bits⟩|bits|⟨up,high,bits⟩
  · rw [zphC,if_pos low]
    exact ⟨0,acr_bits rp (Or.inl rfl) costL below (by omega)⟩
  · exact ⟨0,acr_bits rp (Or.inl rfl) costU either (by omega)⟩
  have scale : AcrScale m t (zphC e j u) u 3 :=
    Or.inr ⟨by rw [zphC,if_neg up.not_ge],1,even,high,rfl⟩
  exact ⟨3,acr_bits rp scale costU either bits⟩

#print axioms acr_bits
#print axioms acr_window

end FiveSeedForest
