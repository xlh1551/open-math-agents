import BetulaPath

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem btl_nineteen : ∀ X L E : Fin 3,
    (64*(2^(6*X.val+4)+2^(6*L.val+1))+15)%19 ≠ (64*(2^(6*E.val+1)+1))%19 := by
  decide +kernel

theorem btl_zero (R : BtlRun e d u g m t f x q a)
    (hit : rdoU d a 24=0xf00000) : 19∣2^(a+2-t+4)*((d-1)/2^u)+15 := by
  have large := R.main.large
  have eq := btl_pair R (by decide : 24≤32)
  rw [hit,show a+2-t+24=20+(a+2-t+4) by omega,pow_add, mul_assoc,
    show 0xf00000=2^20*15 by decide,←mul_add] at eq
  have gap : 2^(19-2)∣pavY d m (a+1+24) := by
    rw [eq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by decide : 19-2≤20)) _
  have get := ursinia_gap R.bad (by decide : Nat.Prime 19) (by decide) (by omega)
    (jnc_cycle (by unfold jncPrimitive;decide +kernel : jncPrimitive 19))
    (show (d-1)/2^(m-(a+1+24))=pavY d m (a+1+24) by rfl) gap
  rw [eq] at get
  exact (show Nat.Coprime 19 (2^20) by decide).dvd_of_dvd_mul_left get

theorem btl_exclude (R : BtlRun e d u g m t f x q a)
    (hit : rdoU d a 24=0xf00000) (which : a=t+5 ∨ (a=t ∧ t%6=4 ∧ bayHeight d%6=1)) :
    False := by
  have div := btl_zero R hit
  have large := R.main.large
  rcases which with aft|⟨eq,tt,hh⟩
  · rw [show a+2-t+4=11 by omega] at div
    have dv : 19∣(d-1)/2^u+1 := by omega
    exact saffron_avoid R.bad (by decide : Nat.Prime 19) (by decide)
      (ulmus_small R.bad (by omega)) u dv
  rw [show a+2-t+4=6 by omega] at div
  have tp := R.tp
  have er := btl_six R
  have md := btl_mod R (by decide : 2^18 ≡ 1 [MOD 19]) (by decide)
  have rel := ((md.mul_left 64).add_right 15).symm
  rw [mul_add 64 ((d-1)/2^u) _,show ∀ x y : ℕ, x+y+15=x+15+y by intros;omega] at rel
  have bad := rel.trans (div.modEq_zero_nat.add_right (64*(2^(e%18)+1)))
  rw [zero_add] at bad
  let X : Fin 3 := ⟨(2*bayHeight d+t-2)%18/6,by omega⟩
  let L : Fin 3 := ⟨(t-3)%18/6,by omega⟩
  let E : Fin 3 := ⟨e%18/6,by omega⟩
  have test := btl_nineteen X L E
  rw [show 6*X.val+4=(2*bayHeight d+t-2)%18 by dsimp [X];omega,
    show 6*L.val+1=(t-3)%18 by dsimp [L];omega,
    show 6*E.val+1=e%18 by dsimp [E];omega] at test
  exact test bad

theorem btl_survive (R : BtlRun e d u g m t f x q a) :
    rdoU d a 28=2^28-1 ∧ a=t+1 ∧ t%60=59 ∧ bayHeight d%60=1 ∧
      (e%60=7 ∨ e%60=31 ∨ e%60=43) := by
  rcases btl_cases R with ⟨hit,which⟩|result
  · exact (btl_exclude R hit which).elim
  exact result

#print axioms btl_nineteen
#print axioms btl_zero
#print axioms btl_exclude
#print axioms btl_survive

end FiveSeedForest
