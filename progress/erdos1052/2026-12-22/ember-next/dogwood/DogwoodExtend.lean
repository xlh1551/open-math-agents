import DogwoodTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem dog_extend (H : Sweetpea e d j h u g m q)
    (ap : 0 < A) (size : A≤2^p) (cap : 4*p+g≤u)
    (md : d ≡ A [MOD 2^w]) (room : u+g+4*p≤4*w) :
    d ≡ A [MOD 2^(u/2+1)] := by
  by_cases enough : u/2+1 ≤ w
  · exact md.of_dvd (pow_dvd_pow _ enough)
  have gp := H.gap
  have wide := H.room
  have near := H.lower.near
  have sm := Nat.pow_le_pow_right (by decide : 0<2) (show p+1≤w by omega)
  rw [pow_succ] at sm
  have dw := Nat.pow_le_pow_right (by decide : 0<2) (show w≤j by omega)
  have dp := H.lower.big
  have am := sycamore_separator H.legal (by omega) ap (by omega) md
  obtain ⟨n,X,wn,ox,eq⟩ := tamarisk_factor (by omega : A<d) md
  by_cases late : u/2+1 ≤ n
  · have dv : 2^(u/2+1) ∣ d-A := by
      rw [eq,Nat.add_sub_cancel_left]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ late) _
    exact ((Nat.modEq_iff_dvd' (by omega : A≤d)).mpr dv).symm
  have ou := Nat.odd_iff.mp H.odd
  have de := H.eight
  have od := Nat.odd_iff.mpr (by omega : d%2=1)
  obtain ⟨L,gap,low⟩ := dog_small H ap size cap (n:=n) (by omega)
  have id := dog_early H.lower.first eq gap (v:=u-2*n) (by omega)
  obtain ⟨Y,sum,prod⟩ := tamarisk_quotient od id
  exact (dog_tail H sum low (dog_odd ox (by omega) prod) gap am).elim

#print axioms dog_extend

end FiveSeedForest
