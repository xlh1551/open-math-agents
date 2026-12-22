import MarigoldReduce

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P X Y α β c : ℤ}

theorem marigold_obstruction (bad : PoppyBad e d)
    (H : GingerRecord e d (bayWidth d) h u g m q k)
    (rp : 16≤R) (large : 2^(16*R)≤Nat.log 2 e)
    (xv : X.natAbs=2^((u+3)/2)) (time : w=Nat.log 2 e/2) (sc : u=t+2*w)
    (tiny : 2^t≤4*R) (odd : Odd Q) (op : Odd P) (pr : P.natAbs≤R) (qr : 4*Q<R)
    (inv : P*(q+X) ≡ Q [ZMOD 2^(Nat.log 2 e)]) : False := by
  induction Q using Nat.strong_induction_on generalizing P with
  | h Q ih =>
    by_cases one : Q=1
    · subst Q
      rw [Int.natCast_one] at inv
      have pn : P≠0 := by have := Int.odd_iff.mp op;omega
      have bound := kale_unit H xv pn inv
      exact bound.not_ge (marigold_room rp large pr sc time tiny)
    obtain ⟨p,pp,pq⟩ := Nat.exists_prime_and_dvd one
    by_cases pd : (p:ℤ)∣P
    · obtain ⟨b,Y,lt,le,ob,oy,hit⟩ := marigold_reduce odd op pp pq pd inv
      exact ih b lt ob oy (le.trans pr) (by omega) hit
    obtain ⟨big,room⟩ := marigold_width H rp qr time large
    obtain ⟨α,β,ha,hb,eq⟩ := marigold_shape H pr (by omega : Q≤R) rp time sc xv tiny inv
    have hc := marigold_gamma pr rp tiny
    exact large.not_gt (larkspur_quadratic odd op pp pq pd rp qr pr bad big ha hb hc eq
      (marigold_main H sc) time room)

#print axioms marigold_obstruction

end FiveSeedForest
