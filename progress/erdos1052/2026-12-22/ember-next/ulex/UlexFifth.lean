import UlexShift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ulex_fifth (side : Odd e ∨ 2*j≤e) (res : d%3=1) (below : d<2^j) :
    ¬ThymeFifth e d j := by
  rintro ⟨v,vp,eq,⟨rfl,rfl⟩|⟨rfl,form⟩⟩
  · omega
  have odd : Odd e := side.resolve_right (by omega)
  have ov : Odd v := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp odd;omega)
  have three : 3∣2^v+1 := by simpa only [one_pow] using ov.nat_add_dvd_pow_add_pow 2 1
  have md : 2^v ≡ 2 [MOD 3] := by change 2^v%3=2%3;omega
  rw [eq,mul_comm 5 v,pow_mul] at form
  have poly : d+(2^v)^3+2^v=(2^v)^4+(2^v)^2+1 := by
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0<2^v+1)
    nlinarith only [form]
  have lhs := ((show d ≡ 1 [MOD 3] from res).add (md.pow 3)).add md
  have rhs := ((md.pow 4).add (md.pow 2)).add_right 1
  rw [poly] at lhs
  exact (by decide : ¬(1+2^3+2 ≡ 2^4+2^2+1 [MOD 3])) (lhs.symm.trans rhs)

theorem ulex_path (side : Odd e ∨ 2*j≤e) (res : d%3=1) (big : 1<d)
    (dv : d∣2^e+1) (proper : d<2^e+1) (hp : 3≤h) (below : d<2^j)
    (near : (2^j-d)*2^h≤2*2^j) :
    elmDistance e (2*j)^2<(2*e-elmDistance e (2*j))*(e+6-4*h) := by
  have close : elmDistance d (2^j)*2^(h-1)≤2^j := by
    rw [show elmDistance d (2^j)=2^j-d by unfold elmDistance;omega]
    apply le_of_mul_le_mul_right _ (by decide : 0<2)
    rw [mul_assoc,←pow_succ,Nat.sub_add_cancel (by omega : 1≤h),mul_comm (2^j)]
    exact near
  rw [show e+6-4*h=e+2-4*(h-1) by omega]
  apply (thyme_bound big dv proper (by omega) close).resolve_right
  exact fun h => h.elim (sage_exclude side res below) (ulex_fifth side res below)

#print axioms ulex_fifth
#print axioms ulex_path

end FiveSeedForest
