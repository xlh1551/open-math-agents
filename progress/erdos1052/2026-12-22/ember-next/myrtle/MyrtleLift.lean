import MyrtleBounds

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem myrtle_mod3 (gap : r=p+g) (dg : 6∣g) (tg : T=2^g) :
    g*T*q+X*r*T+2*C*p ≡ g*T*(1+B)+2*C*r*T^2+p*X [MOD 3] := by
  have tm : T ≡ 1 [MOD 3] := by
    obtain ⟨z,eq⟩ := dg
    rw [tg,eq,pow_mul]
    simpa only [one_pow] using (show 2^6 ≡ 1 [MOD 3] by decide).pow z
  have gm : g ≡ 0 [MOD 3] := Nat.modEq_zero_iff_dvd.mpr (by omega)
  have rm : r ≡ p [MOD 3] := by rw [gap];simpa using gm.add_left p
  have a := (((gm.mul tm).mul_right q).add ((rm.mul_left X).mul tm)).add_right (2*C*p)
  have b := (((gm.mul tm).mul_right (1+B)).add
    ((rm.mul_left (2*C)).mul (tm.pow 2))).add_right (p*X)
  apply a.trans
  apply Nat.ModEq.trans _ b.symm
  simp only [zero_mul,zero_add,mul_one,one_pow]
  rw [mul_comm X p,add_comm]

theorem myrtle_lift (res : (p*r)%6=1) (ap : A=2^a)
    (main : L ≡ R [MOD p*r]) (three : L ≡ R [MOD 3]) (even : L ≡ R [MOD 2*A])
    (lo : L<6*A*(p*r)) (hi : R<6*A*(p*r)) : L=R := by
  have ct : Nat.Coprime 3 (p*r) :=
    Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have co : Nat.Coprime (2*A) (3*(p*r)) := by
    rw [ap,←pow_succ']
    exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))).pow_left _
  have h := (Nat.modEq_and_modEq_iff_modEq_mul ct).mp ⟨three,main⟩
  have rel := (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨even,h⟩
  rw [show 2*A*(3*(p*r))=6*A*(p*r) by ring] at rel
  exact rel.eq_of_lt_of_lt lo hi

#print axioms myrtle_mod3
#print axioms myrtle_lift

end FiveSeedForest
