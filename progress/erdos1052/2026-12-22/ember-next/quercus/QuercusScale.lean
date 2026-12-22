import PrimroseLimit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P X α β : ℤ} {S : ℕ → Finset ℕ}

theorem quercus_scale (large : 5≤a) (qr : 4*Q<R) (rt : R<2^a) :
    Q<2^(a-2) := by
  rw [show a=a-2+2 by omega,pow_add] at rt
  omega

theorem quercus_log (large : 5≤a) (qr : Q<2^(a-2)) (lp : 0<l) (lq : l≤Q)
    (nt : n+2≤2*l) (div : T∣Q^2*(n+2)) :
    let m := 2*(a-2)+2+Nat.log 2 l
    T≤2^m ∧ m≤3*a := by
  intro m
  have low : Nat.log 2 l<a-2 :=
    Nat.log_lt_of_lt_pow (by omega) (lq.trans_lt qr)
  have qp : 0<Q := by omega
  have dl := Nat.le_of_dvd (by positivity : 0<Q^2*(n+2)) div
  refine ⟨?_,by unfold m;omega⟩
  have al := Nat.mul_le_mul_left 2 (Nat.lt_pow_succ_log_self (by decide : 1<2) l).le
  apply dl.trans
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left qr.le 2) (nt.trans al)).trans
  unfold m
  rw [←pow_mul,←pow_succ',←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem quercus_charge (large : 5≤a) (lp : 0<l) (nt : n+2≤2*l) (ma : m≤3*a)
    (time : w=s/2) (win : (n+1)*w<n*w+(3*n+3)*a+1+l*max 49 C+m+3) :
    s≤l*(34*a+2*C) := by
  have len := Nat.mul_le_mul_right a (show 3*n+3+3≤6*l by omega)
  have mx := Nat.mul_le_mul_left l (show max 49 C≤49+C by omega)
  have cost := Nat.mul_le_mul_left l (show 98+7≤22*a by omega)
  rw [add_mul,one_mul] at win
  nlinarith only [len,mx,cost,ma,lp,win,show s≤2*w+1 by omega]

#print axioms quercus_scale
#print axioms quercus_log
#print axioms quercus_charge

end FiveSeedForest
