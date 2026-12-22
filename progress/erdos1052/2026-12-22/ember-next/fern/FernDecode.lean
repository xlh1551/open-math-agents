import FernIvy

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fern_decode (big : 1<d) (dvd : d∣2^e+1) (split : e=2*a+u)
    (eq : 2^u*elmDistance d (2^a)^2+1=d*q)
    (below : d<2^a) (close : 4*elmDistance d (2^a)<d) :
    ∃h, PeonyLower e d a h u q ∧ (2^a-d)*2^h≤2*2^a := by
  rw [show elmDistance d (2^a)=2^a-d by unfold elmDistance;omega] at eq close
  let k := Nat.log 2 (2^a-d)
  have low : 2^k≤2^a-d := Nat.pow_log_le_self 2 (by omega)
  have high : 2^a-d<2^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) _
  have lt : k+2<a := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add]
    omega
  let h := a-k
  have ha : h≤a := by unfold h;omega
  have sub : a-h=k := by unfold h;omega
  have cap : 2^a-d<2^(a-h+2) := high.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have near : 2^a<2*d := by omega
  refine ⟨h,⟨dvd,split,big,by omega,ha,by rwa [sub],cap,near,below,eq,peony_quadratic below.le eq,
    peony_limit ha cap near (by omega) eq⟩,?_⟩
  apply (Nat.mul_le_mul_right _ high.le).trans
  rw [←pow_add,show k+1+h=a+1 by omega,pow_succ']

theorem fern_quotient (legal : Ivy (d-1)) (big : 1<d) (odd : Odd e)
    (dvd : d∣2^e+1) (split : e=2*a+u)
    (eq : 2^u*elmDistance d (2^a)^2+1=d*q) :
    49*2^((u+1)/2)<32*q := by
  by_contra! bad
  obtain ⟨res,third,large⟩ := fern_ivy legal big odd dvd
  have cmp := Nat.pow_le_pow_right (by decide : 0<2) (show (u+1)/2≤u by omega)
  have bound : elmDistance d (2^a)^2<2*d := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^u))
    nlinarith only [eq,Nat.mul_le_mul_left d (show q≤2*2^u by omega)]
  have close : 4*elmDistance d (2^a)<d := by
    by_contra! no
    nlinarith only [bound,Nat.pow_le_pow_left no 2,large]
  have below := fern_below legal (by omega) close res
  obtain ⟨h,H,near⟩ := fern_decode big dvd split eq below close
  exact (fern_sharp H odd res third legal near).1.not_ge bad

theorem fern_positive (legal : Ivy (d-1)) (big : 1<d) (odd : Odd e)
    (dvd : d∣2^e+1) (split : e=2*a+u)
    (eq : 2^u*elmDistance d (2^a)^2+1=d*q) :
    2401*2^u<512*q^2 ∧ 4*2^u<q^2 := by
  have gain := Nat.pow_lt_pow_left (fern_quotient legal big odd dvd split eq) (by decide : (2:ℕ)≠0)
  have par := Nat.odd_iff.mp odd
  rw [mul_pow,mul_pow,←pow_mul,show (u+1)/2*2=u+1 by omega,pow_succ' 2 u] at gain
  omega

#print axioms fern_decode
#print axioms fern_quotient
#print axioms fern_positive

end FiveSeedForest
