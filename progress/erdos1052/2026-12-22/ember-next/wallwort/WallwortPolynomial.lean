import WallwortReduce

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {D Q C W Y Z : ℤ}

theorem ww_congruence (base : CrocusBase j l u L D Q Y) (le : L≤j)
    (dvd : (2:ℤ)^L∣W*D-(C+Z)) :
    (2:ℤ)^L∣2^l*Z^2+(2^(l+1)*C+W*Q)*Z+(2^l*C^2+W*Q*C+W^2*Y) := by
  have h₁ := dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (pow_dvd_pow (2:ℤ) le) Q) (W^2)
  have h₂ := dvd_mul_of_dvd_left dvd (2^l*(W*D+(C+Z))+W*Q)
  rw [←base.main] at h₁
  have both := dvd_sub h₁ h₂
  convert both using 1 <;> try rfl
  rw [pow_succ]
  ring

theorem ww_cast (bad : PoppyBad e d) (len : L=bayWidth d-bayHeight d)
    (dvd : (2:ℤ)^L∣W*((2^bayWidth d-d:ℕ):ℤ)-(C+Z)) :
    let u := elmDistance e (2*bayWidth d)+Nat.log 2 e
    ∃ (l : ℕ) (Q Y : ℤ), l≤u ∧ |Q|≤2^u ∧ |Y|≤2^u ∧
      (2:ℤ)^L∣2^l*Z^2+(2^(l+1)*C+W*Q)*Z+(2^l*C^2+W*Q*C+W^2*Y) := by
  subst L
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨q,K,m,side,_,_,ou,scale,sm⟩ := dill_data D free fail
  obtain ⟨l,_,base⟩ := xer_cast side rfl (by omega) fail sm scale
  exact ⟨l,q,K,base.left,base.small,base.right,ww_congruence base (Nat.sub_le _ _) dvd⟩

#print axioms ww_congruence
#print axioms ww_cast

end FiveSeedForest
