import UrospermumComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem vls_power (pp : p.Prime) (cap : k≤Nat.log 2 p+K) :
    2^k≤p*2^K := by
  apply (Nat.pow_le_pow_right (by decide : 0<2) cap).trans
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 pp.ne_zero)

theorem vls_grade (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (pp : p.Prime)
    (fail : e+(u+2*t)+15<4*bayHeight d+(2*Nat.log 2 p+2*K+19)) :
    ∃ q C l, KalmiaSide e d (bayWidth d) (bayHeight d) u q C ∧ d%8=1 ∧ Ivy (d-1) ∧
      u%2=1 ∧ 2*l+4*bayHeight d=e+u+4 ∧ 2^t*q<8*(p*2^K) := by
  obtain ⟨n,S,D,free,rfl,miss⟩ := bad
  subst u
  obtain ⟨q,C,l,H,res,legal,ou,scale,small⟩ := dill_data D free miss
  have ht := fern_candidate D free
  have bound : t+l≤Nat.log 2 p+K+3 := by omega
  refine ⟨q,C,l,H,res,legal,ou,by omega,?_⟩
  calc
    2^t*q < 2^t*2^l := Nat.mul_lt_mul_of_pos_left small (by positivity)
    _ = 2^(t+l) := (pow_add _ _ _).symm
    _ ≤ 2^(Nat.log 2 p+K+3) := Nat.pow_le_pow_right (by decide) bound
    _ = 8*2^(Nat.log 2 p+K) := by rw [pow_add,mul_comm]; rfl
    _ ≤ 8*(p*2^K) := Nat.mul_le_mul_left _ (vls_power pp le_rfl)

theorem vls_difference (md : x ≡ y [MOD p]) (ne : x≠y)
    (hx : x<y+8*(p*2^K)) (hy : y<x+8*(p*2^K)) : UroSigned K p x y := by
  have step (a b : ℕ) (lt : a<b) (hit : a ≡ b [MOD p]) (le : b<a+8*(p*2^K)) :
      ∃ c : ℕ, 0<c ∧ c<2^(K+3) ∧ a+p*c=b := by
    obtain ⟨c,hc,eq⟩ := hlsPrior_jade_difference lt hit
    refine ⟨c,hc,Nat.lt_of_mul_lt_mul_left (a:=p) ?_,eq⟩
    rw [pow_add,show p*(2^K*2^3)=8*(p*2^K) by ring]
    omega
  rcases lt_or_gt_of_ne ne with lt|gt
  · obtain ⟨c,hc,le,eq⟩ := step x y lt md hy
    exact ⟨c,hc,le,Or.inl eq⟩
  obtain ⟨c,hc,le,eq⟩ := step y x gt md.symm hx
  exact ⟨c,hc,le,Or.inr eq⟩

theorem vls_nonzero (md : x ≡ y [MOD 8*p]) (ne : x≠y)
    (hx : x<y+8*(p*2^K)) (hy : y<x+8*(p*2^K)) : 0<K := by
  by_contra! zero
  rw [show K=0 by omega,pow_zero,mul_one] at hx hy
  rcases lt_or_gt_of_ne ne with lt|gt
  · obtain ⟨c,hc,eq⟩ := hlsPrior_jade_difference lt md
    have := Nat.le_mul_of_pos_right (8*p) hc
    omega
  obtain ⟨c,hc,eq⟩ := hlsPrior_jade_difference gt md.symm
  have := Nat.le_mul_of_pos_right (8*p) hc
  omega

#print axioms vls_power
#print axioms vls_grade
#print axioms vls_difference
#print axioms vls_nonzero

end FiveSeedForest
