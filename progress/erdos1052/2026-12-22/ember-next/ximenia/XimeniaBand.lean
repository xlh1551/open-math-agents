import XimeniaLow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α : Type} {S : Finset α} {f : α → ℤ} {ρ : α → ℕ}

theorem xm_band (card : S.card<2^r) (wide : a+(r+n)≤b) (stop : b≤L)
    (dvd : (2:ℤ)^L ∣ ∑ i ∈ S, f i)
    (size : ∀ i ∈ S, |f i|≤2^(ρ i+n))
    (ord : ∀ i ∈ S, (2:ℤ)^(ρ i)∣f i)
    (gap : ∀ i ∈ S, a≤ρ i → ρ i<b → a+(r+n)≤ρ i ∧ ρ i+(r+n)≤b) :
    (∑ i ∈ S, if a≤ρ i ∧ ρ i<b then f i else 0)=0 := by
  have lo := xm_low card (by omega : r+n≤a+(r+n)) (by omega) dvd size ord
    (fun i hi => by have := gap i hi;omega)
  have hi := xm_low card (by omega : r+n≤b) stop dvd size ord
    (fun i hi => by have := gap i hi;omega)
  have eq := congrArg₂ (· - ·) hi lo
  rw [←Finset.sum_sub_distrib,sub_zero] at eq
  refine Eq.trans ?_ eq
  apply sum_congr rfl
  intro i hi
  have := gap i hi
  split_ifs <;> omega

#print axioms xm_band

end FiveSeedForest
