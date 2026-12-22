import YaconPrefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def yaSpan (e d p : ℕ) := elmDistance e (2*bayWidth d)+3*Nat.log 2 e+2*p+8

theorem ya_length (bad : PoppyBad e d) (len : L=bayWidth d-bayHeight d) :
    L≤e ∧ e≤5*L := by
  obtain ⟨n,F,data,free,rfl,fail⟩ := bad
  obtain ⟨big,near,_,_,_,_⟩ := (iris_candidate data free).resolve_left (Nat.not_le.mpr fail)
  have high := fern_candidate data free
  unfold elmDistance at near
  omega


variable {W C Q D A B Y Z : ℤ}

theorem ya_identity (h : 3*T≤H) (dv : (2:ℤ)^H ∣ B)
    (rep : (2:ℤ)^(H+3*T) ∣ W*D-(C+(A+B)))
    (total : (2:ℤ)^(H+3*T) ∣ 2^l*(A+B)^2+(2^(l+1)*C+W*Q)*(A+B)+Z)
    (pre : (2:ℤ)^(H+3*T) ∣ (2^l*A^2+(2^(l+1)*C+W*Q)*A+Z)-Y) :
    (2:ℤ)^(H+3*T) ∣ (B*W)*(2^(l+1)*D+Q)- -Y := by
  have sq : (2:ℤ)^(H+3*T)∣2^l*(B*B) :=
    dvd_mul_of_dvd_right ((pow_dvd_pow (2:ℤ) (by omega : H+3*T≤H+H)).trans
      (by rw [pow_add];exact mul_dvd_mul dv dv)) _
  have eq := dvd_add (dvd_add (dvd_sub total pre) sq) (dvd_mul_of_dvd_right rep (2^(l+1)*B))
  convert eq using 1 <;> try rfl
  rw [pow_succ]
  ring

#print axioms ya_length
#print axioms ya_identity

end FiveSeedForest
