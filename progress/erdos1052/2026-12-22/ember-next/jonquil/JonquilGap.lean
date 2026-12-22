import JonquilSquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jon_gap (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) (2*bayWidth d-e) t m q) :
    2^(2*bayWidth d-e)+9≤q := by
  obtain ⟨band,sc⟩ := fox_band bad upper H
  have width : 4*bayHeight d+2*bayWidth d≤2*e := by
    obtain ⟨n,S,D,free,rfl,fail⟩ := bad
    exact (endive_width D free fail upper).1
  have lim := Nat.pow_le_pow_right (by decide : 0<2) (show 2*bayWidth d-e≤m-2 by omega)
  have low := (lantana_bound band).1
  have off := (haw_elder bad upper H).off
  have md := (eust_residue bad upper H (R:=(2:ℤ)^(e/2)) (Int.ModEq.refl _)).2.2.1
  unfold Nat.ModEq at md
  omega

theorem jon_upper (bad : PoppyBad e d) (upper : e<2*bayWidth d) :
    let j := bayWidth d
    let u := 2*j-e
    let q := ((2^j-d)^2+2^u)/d
    2^u+9≤q ∧ ∀ v : ℕ, q≠2^u+(2^v-1)^2 ∧ q≠2^u+(2^v+1)^2 := by
  intro j u q
  obtain ⟨f,x,m,p,H,_⟩ := eust_data bad upper (R:=(2:ℤ)^(e/2)) (Int.ModEq.refl _)
  have main := H.high.first
  rw [←H.hu] at main
  have val : q=p := by
    unfold q u j
    rw [main,Nat.mul_div_cancel_left _ H.high.big.le]
  rw [val]
  refine ⟨jon_gap bad upper H,?_⟩
  intro v
  obtain ⟨minus,plus⟩ := jon_square bad upper H v
  have pos : 1≤2^v := by exact (show 0<2^v by positivity)
  constructor
  · intro eq
    apply minus
    rw [eq,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub pos,←neg_sq,neg_sub]
    push_cast
    rfl
  intro eq
  apply plus
  rw [eq,add_comm (1:ℤ)]
  push_cast
  rfl

#print axioms jon_gap
#print axioms jon_upper

end FiveSeedForest
