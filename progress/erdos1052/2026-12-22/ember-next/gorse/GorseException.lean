import GorseExact

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem gorse_not_one (H : GingerRecord e d j h u g m q k)
    (low : 3≤g) (mod3 : g%3≠2) (eq : e*k=2^u+2) : False := by
  have pos : 0<2^((u+3)/2) := by positivity
  have grade := H.grade
  have scale := H.scale
  have odd := H.odd
  rcases H.witness.eq with ⟨_,hit⟩|⟨sign,hit⟩
  · have := H.oq
    omega
  have early : g≤8 := by
    by_contra! late
    have z := jade_lift H.witness.lower (by omega)
    omega
  have three : g=3 := by omega
  have val : m=(u+3)/2 := by omega
  have := H.upper
  rw [val] at this
  omega

theorem gorse_nosmall (H : GingerRecord e d j h u g m q k)
    (oe : e%2=1) (odd : A%2=1) (large : 3≤A) (small : A≤127)
    (cp : 0<c) (rep : A*e=2^a+c) (ap : 0<a)
    (low : 3≤g) (mod3 : g%3≠2) : 5*A≤c*k := by
  by_contra! miss
  have kp := (Nat.le_mul_of_pos_left k cp).trans_lt miss
  have ev := (gorse_even H.ek).resolve_right (by omega)
  obtain ⟨left,right⟩ := gorse_close H small rep miss
  have eq := gorse_exact large kp ev left right
  have twice := gorse_twice odd H.ek oe kp eq
  have ctwo : c≤2 := by
    by_contra! bad
    have aux := Nat.mul_le_mul_right k (show 3≤c by omega)
    omega
  have div := dvd_pow_self 2 ap.ne'
  have co : c=1 := by
    have ev' : A*e%2=1 := by rw [Nat.mul_mod,odd,oe]
    omega
  apply gorse_not_one H low mod3
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0<A)
  rw [←mul_assoc,rep,co,add_mul,one_mul,mul_add A,eq,mul_comm (2^a),mul_comm A 2,twice]

#print axioms gorse_not_one
#print axioms gorse_nosmall

end FiveSeedForest
