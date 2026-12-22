import TiliaIdentity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tilia_family (D : Waterlily d j h m q) (wm : m=w+2)
    (oq : q%2=1) (nz : q%15≠0) (large : 2*a<w) (am : A+1=2^(a+1))
    (reg : a%2=1 ∨ ¬(q ≡ 3*2^w [MOD 15])) :
    let U := A^2*2^(w-2*a)
    2*(q+U)<2^(2*(a+1))*(elmDistance q U)^2 := by
  let T := 2^(w-2*a)
  let U := A^2*T
  let v := w+1-a
  let L := 2*(a+1)
  have ap : 0<A := by
    have : 1≤2^a := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ] at am
    omega
  have dv := dvd_pow_self 2 (show w-2*a≠0 by omega)
  have u2 : 2∣U := dvd_mul_of_dvd_right dv _
  have ne : q≠U := by omega
  have sc : 2^w=(2^a)^2*T := by
    unfold T;rw [←pow_mul,←pow_add,show a*2+(w-2*a)=w by omega]
  have vr : 2^v=2*2^a*T := by
    unfold T v;rw [←pow_succ',←pow_add,show a+1+(w-2*a)=w+1-a by omega]
  have scale : A^2*(2^v)^2*q=4*q*U*2^(m-2) := by
    rw [show m-2=w by omega,sc,vr]
    unfold U
    ring
  have lp : 2≤L := by unfold L;omega
  have time : v+L≤2*m+3 := by unfold v L;omega
  change 2*(q+U)<2^L*(elmDistance q U)^2
  by_contra! no
  have div : 4∣2^L*(elmDistance q U)^2 := dvd_mul_of_dvd_left (pow_dvd_pow 2 lp) _
  obtain ⟨V,t,sum,cuts⟩ := qm_prefix D ap (by omega : 1≤L) time scale ne (by omega)
  have zero := tilia_period D.legal ap (by decide : 0<1)
    (by rw [mul_one];exact am : A*1+1=2^(a+1)) le_rfl cuts
  rw [one_mul] at zero
  rw [pow_succ'] at am
  have exc := tilia_exception (tilia_phase D am vr sum zero) sc nz
  rcases reg with odd|non
  · omega
  exact non exc.2

#print axioms tilia_family

end FiveSeedForest
