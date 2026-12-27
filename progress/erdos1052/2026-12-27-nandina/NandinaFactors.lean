import MahoniaDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def ndnFactors (U X : ℕ) : Finset ℕ :=
  if 0<X ∧ X<2^(U+1) then X.primeFactors.filter (fun p => 2^((U+4)/4)≤p) else ∅

theorem ndn_mem_factors (ep : e.Prime) (big : 2^((U+4)/4)≤e) (dvd : e∣X)
    (pos : 0<X) (lt : X<2^(U+1)) : e∈ndnFactors U X := by
  rw [ndnFactors,if_pos ⟨pos,lt⟩]
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨ep,dvd,pos.ne'⟩,big⟩

theorem ndn_factors_card (U X : ℕ) : (ndnFactors U X).card≤3 := by
  unfold ndnFactors
  split
  · rename_i ok
    let b := (U+4)/4
    let T := X.primeFactors.filter (fun p => 2^b≤p)
    change T.card≤3
    by_contra! many
    have sub : T⊆X.primeFactors := filter_subset _ _
    have dv := (Finset.prod_dvd_prod_of_subset T X.primeFactors
      (fun p => p) sub).trans (Nat.prod_primeFactors_dvd X)
    have bound : 2^(U+1)≤X := by
      calc
        _ ≤ 2^(b*4) := Nat.pow_le_pow_right (by decide) (by unfold b;omega)
        _ = (2^b)^4 := pow_mul _ _ _
        _ ≤ (2^b)^T.card := Nat.pow_le_pow_right (by positivity) many
        _ = ∏ _p ∈ T, 2^b := (prod_const _).symm
        _ ≤ ∏ p ∈ T, p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          (fun _ hp => (mem_filter.mp hp).2)
        _ ≤ X := Nat.le_of_dvd ok.1 dv
    exact ok.2.not_ge bound
  simp

noncomputable def ndnQuot (a A : ℕ) : Finset ℕ :=
  (range (2^a)).filter fun q => (A+1)*q ≡ 1 [MOD 2^a]

theorem ndn_quot_card (a : ℕ) (odd : Odd (A+1)) : (ndnQuot a A).card≤1 := by
  apply card_le_one.mpr
  intro q hq r hr
  obtain ⟨lq,mq⟩ := mem_filter.mp hq
  obtain ⟨lr,mr⟩ := mem_filter.mp hr
  have eq : q%2^a=r%2^a := Nat.ModEq.cancel_left_of_coprime
    ((Nat.coprime_two_right.mpr odd).pow_right a).symm (mq.trans mr.symm)
  rwa [Nat.mod_eq_of_lt (mem_range.mp lq),Nat.mod_eq_of_lt (mem_range.mp lr)] at eq

#print axioms ndn_mem_factors
#print axioms ndn_factors_card
#print axioms ndn_quot_card

end FiveSeedForest
