import UvulariaLog

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {c X Δ : ℤ}

theorem uvularia_low (cp : 0<C) (ap : 2≤a) (la : L<a)
    (rep : (A:ℤ)*e=C*2^a+c) (co : c.natAbs≤2^L) : C*2^(a-1)≤A*e := by
  have sm := co.trans (Nat.pow_le_pow_right (by decide) (by omega : L≤a-1))
  have lift := sm.trans (Nat.le_mul_of_pos_left (2^(a-1)) cp)
  have id : ((A*e:ℕ):ℤ)=((C*2^a:ℕ):ℤ)+c := by push_cast;exact rep
  rw [show C*2^a=C*2^(a-1)*2 by rw [mul_assoc,←pow_succ,Nat.sub_add_cancel (by omega)]] at id
  omega

theorem uvularia_even (H : GingerRecord e d j h u g m q k)
    (oc : Odd C) (rp : 2≤r) : 2≤((A:ℤ)*2^r-C*k).natAbs := by
  have even : (C*k)%4=2 := by
    rw [Nat.mul_mod,hyssop_even H]
    have := Nat.odd_iff.mp oc
    omega
  have four : 4∣A*2^r := dvd_mul_of_dvd_right (pow_dvd_pow 2 rp) _
  rw [show (A:ℤ)*2^r=((A*2^r:ℕ):ℤ) by norm_cast,
    show (C:ℤ)*k=((C*k:ℕ):ℤ) by norm_cast]
  omega

#print axioms uvularia_low
#print axioms uvularia_even

end FiveSeedForest
