import WoodruffSquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem woodruff_conditional (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (odd : Odd e) (dvd : F.value∣2^e+1)
    (low : 3≤p) (dv : p∣e) (mp : 0<M) (side : WoodruffSide e F.value p M)
    (small : 9*(tansySlope p)^2≤e → ∃ l : ℕ, M≤2^l ∧ 16*l^2≤e) :
    e<tansyCoeff p*(e+4-4*F.cost m) := by
  let G := e+4-4*F.cost m
  let W := max (10*tansyLift p) (G+8)
  let u := elmDistance e (2*F.width)
  have gp : 3≤G := by
    have := fern_forest F mm least odd dvd
    unfold G
    omega
  have kp : 0<tansySlope p := Nat.succ_pos _
  have first : 10*tansyLift p≤W := le_max_left _ _
  have second : e+4-4*F.cost m+8≤W := le_max_right _ _
  obtain ⟨sw,le⟩ := tansy_gap low gp
  by_contra! large
  unfold tansyCoeff at large
  obtain ⟨big,high⟩ := woodruff_large gp large
  obtain ⟨l,cap,slack⟩ := small big
  have raw := woodruff_transfer F mm least odd dvd low dv mp cap side (w:=max W u)
    (sw.trans (le_max_left W u)) (second.trans (le_max_left _ _)) (le_max_right _ _)
  have key := woodruff_slack big slack
    (tansy_absorb (show 10*tansyLift p≤max W u+2*l by omega) raw)
  rcases le_total u W with near|far
  · rw [max_eq_left near] at key
    exact woodruff_near (show 0<e by have := Nat.odd_iff.mp odd;omega) le high key
  rw [max_eq_right far] at key
  exact woodruff_far kp (vervain_width F mm least odd dvd) high key

#print axioms woodruff_conditional

end FiveSeedForest
