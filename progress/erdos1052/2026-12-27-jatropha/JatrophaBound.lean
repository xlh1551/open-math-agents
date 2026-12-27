import JatrophaCorner
import JatrophaExclude

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem jtr_floor {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (near : padicValNat 2 n≤2*bayWidth d+30) :
    let e := padicValNat 2 n
    81≤e+4-4*bayHeight d ∧ 93≤Nat.log 2 e ∧ 2^93≤e := by
  intro e
  unfold e
  have gap : 81≤padicValNat 2 n+4-4*bayHeight d := by
    rcases lt_or_ge (padicValNat 2 n) (2*bayWidth d) with upper|lower
    · have := (hls_sharp D free bad upper pp fac).1
      omega
    have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
    by_contra! lt
    obtain ⟨u,m,q,H,l,lo,hi,rel⟩ := jtr_corner fail pp fac lower near (by omega)
    exact jtr_exclude fail H l lo hi rel
  have size : 93≤Nat.log 2 (padicValNat 2 n) := by omega
  exact ⟨gap,size,(Nat.pow_le_pow_right (by decide : 0<2) size).trans
    (Nat.pow_log_le_self 2 (by omega))⟩

theorem jtr_bound {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (near : padicValNat 2 n≤2*bayWidth d+30) :
    let e := padicValNat 2 n
    4*bayHeight d+min (Nat.log 2 e) 92≤e+15 := by
  intro e
  by_cases ok : 4*bayHeight d+Nat.log 2 e≤e+15
  · omega
  have := (jtr_floor D free pp fac (Nat.lt_of_not_ge ok) near).1
  unfold e
  omega

theorem jtr_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (near : padicValNat 2 n≤2*bayWidth d+30) (small : padicValNat 2 n<2^93) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  exact small.not_ge (jtr_floor D free pp fac bad near).2.2

#print axioms jtr_floor
#print axioms jtr_bound
#print axioms jtr_height

end FiveSeedForest
