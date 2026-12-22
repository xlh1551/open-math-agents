import NerineWide

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nerine_gain (W : NettleUpper e d f x j h q)
    (pp : p.Prime) (op : Odd p) (fac : e=p^2) (large : 361≤e) (dv : 120*e∣d-1)
    (legal : Ivy (d-1)) (oh : h%2=1) (ou : u%2=1) (ux : u=j-x)
    (room : u+3≤j) (sc : 2*k+4*h=e+u)
    (lo : 2^k<q) (hi : q≤2^(k+2)) : 120*p≤q ∨ 40*p≤2^u := by
  have H : KalmiaSide e d j h u q (2^u) := Or.inr ⟨rfl,f,x,ux,W⟩
  obtain ⟨md,eight⟩ := nerine_partner H pp op fac large dv
  have ee : e%8=1 := by rw [fac];exact nerine_eight op
  have ne := nerine_upper W legal ee oh ux ou room sc lo hi
  obtain ⟨small,_,same,_⟩ := nerine_shape (q:=q) ou ((u+1)/2) (by omega)
  have both : 2^((u+3)/2)+q ≡ 1+2^u+2*2^u [MOD 8] := by
    rw [add_comm _ q];exact eight.add same
  have hit := nerine_far (b:=3) op md both ne
  have pos : 0<2^((u+3)/2) := by positivity
  omega

theorem nerine_power (fac : e=p^2) (large : 0<e) (step : t*p≤2^x)
    (lt : 2^b<t^2) : Nat.log 2 e+b+1≤2*x := by
  have scaled : 2^b*e<(t*p)^2 := by rw [mul_pow,←fac];exact Nat.mul_lt_mul_of_pos_right lt large
  have low := ((Nat.mul_le_mul_left (2^b) (Nat.pow_log_le_self 2 large.ne')).trans_lt
    scaled).trans_le (Nat.pow_le_pow_left step 2)
  rw [←pow_add,add_comm b,←pow_mul,mul_comm x 2] at low
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp low

#print axioms nerine_gain
#print axioms nerine_power

end FiveSeedForest
