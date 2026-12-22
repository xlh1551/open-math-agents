import IvyRead

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem ivy_equal (bp : 0<b) (width : 2*b≤2^m) (dv : q∣b*t^2)
    (mix : y ≡ x+q^2*(k*p*t^2*z) [MOD q^3])
    (lo : 2^m*y<2^m*x+2*q^3) (hi : 2^m*x<2^m*y+2*q^3) : x=y := by
  have zero : q^3∣b*(q^2*(k*p*t^2*z)) := by
    obtain ⟨s,hs⟩ := dv
    refine ⟨k*p*s*z,?_⟩
    rw [show b*(q^2*(k*p*t^2*z))=q^2*(k*p*z)*(b*t^2) by ring,hs]
    ring
  have mod := mix.mul_left b
  rw [mul_add] at mod
  have same := mod.trans (Nat.add_modEq_left_iff.mpr zero)
  rcases le_total x y with le|le
  · exact ivy_close same width le lo bp
  exact (ivy_close same.symm width le hi bp).symm

theorem ivy_mixed (odd : Odd q) (base : 2^r=1+q*t) (bp : 0<b) (width : 2*b≤2^m)
    (dv : q∣b*t^2) (link : q^2+2^u+2^l*z ≡ 0 [MOD q^3])
    (step1 : x ≡ 2^(r*k)*z [MOD q^3]) (step2 : y ≡ 2^(r*p)*z [MOD q^3])
    (step3 : w ≡ 2^(r*(k+p))*z [MOD q^3])
    (lo : 2^m*(z+w)<2^m*(x+y)+2*q^3) (hi : 2^m*(x+y)<2^m*(z+w)+2*q^3) :
    q∣k*p*t^2 := by
  have mix : z+w ≡ x+y+q^2*(k*p*t^2*z) [MOD q^3] :=
    ((Nat.ModEq.refl z).add step3).trans
      ((ivy_expand base k p z).trans ((step1.add step2).symm.add_right _))
  have same := ivy_equal bp width dv mix lo hi
  rw [same] at mix
  have hit := Nat.add_modEq_left_iff.mp mix.symm
  rw [show q^3=q^2*q by ring] at hit
  have qp : 0<q := by have := Nat.odd_iff.mp odd;omega
  have first := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<q^2) hit
  have rem := (dvd_pow_self q (by decide : 3≠0)).trans (Nat.modEq_zero_iff_dvd.mp link)
  have both := dvd_mul_of_dvd_right rem (k*p*t^2)
  rw [mul_add,mul_left_comm (k*p*t^2) (2^l)] at both
  have cap := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right first (2^l))).mpr both
  have final := ivy_cancel (n:=1) odd (by rw [pow_one];exact cap) (by decide)
  rwa [pow_one] at final

#print axioms ivy_equal
#print axioms ivy_mixed

end FiveSeedForest
