import FernGrowth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fern_estimate (size : 128≤M) (log : s=Nat.log 2 M) :
    13^(2*s+20)*(fernBand M).card≤2^28*(s*16^(2*s+20)) := by
  have big : 7≤s := log.symm ▸ Nat.le_log_of_pow_le (by decide : 1<2) (show 2^7≤M from size)
  let t := 2*s+20
  have bd : (fernSet M s).card≤(8*s+72)*(edelSet t).card := by
    unfold fernSet
    exact (card_filter_le _ _).trans (card_image_le.trans_eq (by rw [card_product,card_range]))
  have extra := magnolia_wide_card (by omega : 3≤M) (fernSet M s)
    (fun _ hq => (mem_filter.mp hq).2)
  unfold fernBand
  rw [←log]
  have lim := (extra.trans (Nat.mul_le_mul_left 4 bd)).trans
    (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (show 8*s+72≤20*s by omega)))
  apply (Nat.mul_le_mul_left _ lim).trans
  have z := Nat.mul_le_mul_left s (edel_total t)
  change 13^t*_≤2^28*(s*16^t)
  nlinarith only [z,Nat.zero_le (s*16^t)]

theorem fern_count (size : 128≤M) : (fernBand M).card^5≤2^225*M^3 := by
  let s := Nat.log 2 M
  have step := Nat.pow_le_pow_left (fern_estimate size (show s=Nat.log 2 M from rfl)) 5
  rw [mul_pow,mul_pow] at step
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(13^(2*s+20))^5)
  apply step.trans
  apply (Nat.mul_le_mul_left _ (fern_power s)).trans
  rw [mul_left_comm,←pow_mul (2:ℕ) 28,←pow_add,show 28*5+(3*s+85)=225+s*3 by omega,
    pow_add 2 225,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.pow_log_le_self 2 (show M≠0 by omega)) 3))

theorem fern_discriminant (size : 128≤M) :
    (fernBand M).card^5≤2^225*M^3 ∧
    ∀e,100*M<e → e≤200*M → e∉fernBand M →
    ∀d,EdelPath d → 1<d → d∣2^e+1 →
    ∀a u q,e=2*a+u → 0<u → 1<q → 2^u*elmDistance d (2^a)^2+1=d*q →
      4*2^u<q^2 := by
  refine ⟨fern_count size,?_⟩
  intro e lo hi away d legal big dvd a u q split up other eq
  exact lt_of_not_ge (fun disc => away (fern_hit size lo hi legal big dvd split up other eq disc))

#print axioms fern_estimate
#print axioms fern_count
#print axioms fern_discriminant

end FiveSeedForest
