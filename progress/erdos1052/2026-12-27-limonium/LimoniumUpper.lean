import KigeliaExamples

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem lmn_upper_sign (jp : M∣2^j) (ex : d+M*f=2*2^j+q)
    (dd : A+1 ≡ d [MOD M]) (rp : r ≡ p [MOD M])
    (eq : 1+3*M+15*p*c=V+q) : 0+15*(r*c) ≡ A+V [MOD M] := by
  have a : d+M*f ≡ d [MOD M] := by
    simpa only [add_zero] using ((dvd_mul_right M f).modEq_zero_nat.add_left d)
  have b : 2*2^j+q ≡ q [MOD M] := by
    simpa only [zero_add] using ((dvd_mul_of_dvd_right jp 2).modEq_zero_nat.add_right q)
  rw [ex] at a
  have dq := (dd.trans a.symm).trans b
  have z : 1 ≡ 1+3*M [MOD M] := by
    simpa only [add_zero] using ((dvd_mul_left M 3).modEq_zero_nat.add_left 1).symm
  apply Nat.ModEq.add_left_cancel' 1
  rw [zero_add,show 1+(A+V)=V+(A+1) by omega]
  have md := z.add ((rp.mul_right c).mul_left 15)
  rw [←mul_assoc 15 p,eq] at md
  exact md.trans (dq.symm.add_left V)

theorem lmn_upper (H : EndiveRecord e d j h u g m t f x q)
    (pp : p.Prime) (op : Odd p) (fac : e=p^2) (dv : 120*e∣d-1)
    (lo : 27≤u) (distance : 4*h+2*j+72≤2*e) (bad : e+15<4*h+Nat.log 2 e)
    (dd : A+1 ≡ d [MOD 2^u]) (rp : r ≡ p [MOD 2^u]) :
    ∃ c : ℕ, 0<c ∧ (15*c)^2≤2^(u-12) ∧ 0+15*(r*c) ≡ A+2^((u+3)/2) [MOD 2^u] := by
  have sp := H.main.split
  have ux := H.ux
  have sc := H.scale
  have gr := H.grade
  have large := H.large
  have gap : u+38≤m := by omega
  obtain ⟨w,pos,eq,le⟩ := kgl_upper_signed H pp op fac dv lo gap
  refine ⟨8*w,by omega,?_,?_⟩
  · have hi := (lantana_bound H.band).2
    rw [Nat.sub_add_cancel (show 2≤m by omega)] at hi
    refine kgl_power (x:=m) fac (by omega) ?_ (by omega)
    rw [show 15*(8*w)*p=120*(p*w) by ring]
    omega
  have ex := H.main.ex
  rw [←ux] at ex
  apply lmn_upper_sign (pow_dvd_pow 2 (show u≤j by omega)) ex dd rp
  rw [show 15*p*(8*w)=120*(p*w) by ring]
  exact eq

#print axioms lmn_upper_sign
#print axioms lmn_upper

end FiveSeedForest
