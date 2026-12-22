import GalanthusWords

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α β γ : ℤ}

theorem gal_reduce (h : α ≡ β [ZMOD 2^w]) (le : k≤w) : α ≡ β [ZMOD 2^k] :=
  h.of_dvd (pow_dvd_pow (2:ℤ) le)

theorem gal_divide (h : 2^k*α ≡ 2^k*β [ZMOD 2^w]) (le : k+l≤w) :
    α ≡ β [ZMOD 2^l] := by
  have hit := gal_reduce h le
  rw [pow_add] at hit
  exact Int.ModEq.mul_left_cancel' (by positivity) hit

theorem gal_correction (h : GalVal k α) (hit : β ≡ 0 [ZMOD 2^l]) (lt : k<l) :
    GalVal k (α+β) := by
  apply gal_down h _ lt
  simpa only [add_zero] using hit.add_left α

theorem gal_one (p : ℕ) (le : l≤p) : (1:ℤ)+2^p ≡ 1 [ZMOD 2^l] := by
  simpa only [add_zero] using (gal_zero (gal_pow p) le).add_left 1

theorem gal_ends (ix : Ivy x) (iy : Ivy Y) (of' : f%2=1)
    (top : 2^l ∣ Y/2^L+1+f) (lt : k<l) (ord : GalVal k ((x:ℤ)+f)) :
    k%4=0 ∨ k%4=1 := by
  have ev : Y/2^L%2=0 := by
    have := (dvd_pow_self 2 (by omega : l≠0)).trans top
    omega
  have aux := Int.natCast_modEq_iff.mpr top.modEq_zero_nat
  push_cast at aux
  apply gal_conflict ix iy ev
  apply gal_down ord _ lt
  have val := aux.sub_left ((x:ℤ)+f)
  rw [sub_zero] at val
  rw [show (x:ℤ)+1-((↑(Y/2^L):ℤ)+2)=(x:ℤ)+f-(↑(Y/2^L)+1+f) by ring]
  exact val

#print axioms gal_reduce
#print axioms gal_divide
#print axioms gal_correction
#print axioms gal_one
#print axioms gal_ends

end FiveSeedForest
