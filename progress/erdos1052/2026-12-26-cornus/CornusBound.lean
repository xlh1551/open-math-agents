import CornusSquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem crn_even (R : BtlRun e d u g m t f x q a) :
    2*a+5≤m ∧ m%4=1 ∧ 2^24∣q-1 := by
  obtain ⟨_,atp,tr,_,er⟩ := btl_survive R
  have rm := R.room
  have tp := R.tp
  have off := R.main.offset
  have sc := R.main.scale
  have gr := R.main.grade
  have phase : m%4=1 := by omega
  have eq := crn_shift R (by omega : t-1≤m) le_rfl
  rw [pavY,jsnBottom,Nat.sub_self,pow_zero,Nat.div_one,Nat.div_one] at eq
  have dv := arb_power R.bad R.main tp R.head
  have right := dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 24≤m+1-t)) ((d-1)/2^u)
  have left := pow_dvd_pow 2 (by omega : 24≤m-2)
  have even : 2^24∣q-1 := by omega
  refine ⟨?_,phase,even⟩
  by_contra! no
  have endp : a+1+a=m := by omega
  have bot := (crn_repr R (by omega : a≤a+1) endp.le).2.2
  rw [crn_ones R (by omega) endp.le,endp,jsnBottom,Nat.sub_self,pow_zero,Nat.div_one] at bot
  have l := pow_dvd_pow 2 (by omega : 1≤a+a-1)
  have r := pow_dvd_pow 2 (by omega : 1≤a)
  omega

theorem crn_endpoint (R : BtlRun e d u g m t f x q a) :
    3*a+29≤m ∧ m%4=1 ∧ 2^24∣q-1 := by
  obtain ⟨lo,phase,dv⟩ := crn_even R
  have tp := R.tp
  have lb := R.lb
  have four := R.dv
  refine ⟨?_,phase,dv⟩
  have late : 3*a+2<m := by
    by_contra! no
    have bot := (crn_square R (by omega : m-(2*a+2)≤a) (by omega)).2
    rw [Nat.add_sub_of_le (by omega : 2*a+2≤m),jsnBottom,Nat.sub_self,pow_zero,Nat.div_one] at bot
    have even := dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 1≤m-(2*a+2))) ((2^a)^2+2*2^a)
    omega
  have bot := (crn_square R (le_refl a) (by omega)).2
  have odd := dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 1≤a)) ((2^a)^2+2*2^a)
  by_contra! no
  have le : m-(2*a+2+a)+1≤24 := by omega
  have even := (pow_dvd_pow 2 le).trans dv
  rw [pow_succ] at even
  have cut := (pow_dvd_pow 2 (by omega : m-(2*a+2+a)≤24)).trans dv
  have nxt : 2∣(q-1)/2^(m-(2*a+2+a)) := by
    apply Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<(2:ℕ)^(m-(2*a+2+a)))
    rwa [Nat.mul_div_cancel' cut]
  unfold jsnBottom at bot
  omega

theorem crn_limit (R : BtlRun e d u g m t f x q a) : 5079≤Nat.log 2 e := by
  have hi := (crn_endpoint R).1
  have eq := (btl_survive R).2.1
  have phase := (btl_phase R).2.1
  have tp := R.tp
  have sc := R.main.scale
  have off := R.main.offset
  have gr := R.main.grade
  have sp := R.main.main.split
  have lt := R.main.main.lt
  have ux := R.main.ux
  have dist : u=elmDistance e (2*bayWidth d) := by unfold elmDistance;omega
  have lim := (hb_data R.bad dist (show g=e+4-4*bayHeight d by omega)).2.1
  omega

#print axioms crn_even
#print axioms crn_endpoint
#print axioms crn_limit

end FiveSeedForest
