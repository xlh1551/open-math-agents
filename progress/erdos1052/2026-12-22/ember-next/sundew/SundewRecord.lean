import SundewWrap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {c X Δ : ℤ}

theorem sundew_record (bad : PoppyBad e d)
    (H : GingerRecord e d (bayWidth d) (bayHeight d) u g m q k)
    (gp : 3≤g) (rep : (e:ℤ)=2^a+c) (co : c.natAbs≤2^L)
    (ap : 2≤a) (low : 2^(a-1)≤e) :
    2*a+Nat.log 2 a≤u+g+2*L+Nat.log 2 (2*g+3)+67 := by
  let r := u-a
  let B := max (L+r) m
  let w := min a r
  let t := u-2*w
  let x := u+g+2*L+2-2*a
  have log := Nat.le_log_of_pow_le (by decide : 1<2) low
  have split : u=a+r := by have := H.dist;unfold r;omega
  obtain ⟨le,δ,size,md⟩ := sundew_data H gp rep co ap low split
    (show B=max (L+r) m from rfl) (min_le_left _ _) (min_le_right _ _)
  obtain ⟨sp,xe,_,tb,cost,time⟩ := sundew_costs (x:=x) (w:=w) (t:=t) split H.scale
    (show B=max (L+r) m from rfl) le rfl rfl rfl
  have rate := starwort_record bad H sp size md
  have high := sundew_wrap ap rfl time tb cost rate
  omega

#print axioms sundew_record

end FiveSeedForest
