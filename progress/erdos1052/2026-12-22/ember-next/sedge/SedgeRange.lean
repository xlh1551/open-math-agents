import SedgeData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sedge_distance (bad : PoppyBad e d) :
    (max (elmDistance e (2*bayWidth d)) (Nat.log 2 e))^2<2*e*Nat.log 2 e := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨large,_,_,upper,_⟩ := (gardenia_data D free).resolve_left (Nat.not_le_of_gt fail)
  let e := padicValNat 2 n
  have growth := nerine_growth (show 361≤e by omega)
  rcases le_total (Nat.log 2 e) (elmDistance e (2*bayWidth d)) with le|le
  · rw [max_eq_left le]
    exact upper.trans_le (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
  rw [max_eq_right le,pow_two]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

theorem sedge_factor (bad : PoppyBad e d) (gt : 1<p) (dvd : p∣e) :
    e<392*p^4*Nat.log 2 e := by
  have ep : 0<e := lt_of_lt_of_le (by decide) (quill_facts bad).2.2.1
  have step := Nat.pow_le_pow_left (sedge_data bad gt dvd) 2
  rw [mul_pow] at step
  refine Nat.lt_of_mul_lt_mul_right (show e*e<392*p^4*Nat.log 2 e*e from ?_)
  rw [←pow_two]
  apply step.trans_lt
  apply (Nat.mul_lt_mul_of_pos_left (sedge_distance bad) (show 0<(14*p^2)^2 by positivity)).trans_eq
  ring

#print axioms sedge_distance
#print axioms sedge_factor

end FiveSeedForest
