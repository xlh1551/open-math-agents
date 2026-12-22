import AniseZero

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem anise_original (Z : ℕ → ℕ)
    (small : ∀ c : ℕ,∃ B,∀ N≥B,c*Z N≤Nat.log 2 N) (k : ℕ) :
    ∃ B,∀ N≥B,∃ E : Finset ℕ,E⊆Icc 1 N ∧ k*E.card≤Nat.count Nat.Prime (N+1) ∧
      ∀ {n d : ℕ} {S : Finset ℕ},Data n S → CamelliaFree n S d →
        let e := padicValNat 2 n
        e≤N → e∉E → 4*bayHeight d+Z N<e+4 := by
  obtain ⟨B,le⟩ := anise_zero Z small k
  refine ⟨B,fun N hn => ⟨zephyrSmall N (Z N),filter_subset _ _,le N hn,?_⟩⟩
  intro n d S data free e hi outside
  have ge : ¬e+4-4*bayHeight d≤Z N := fun h => outside (zephyr_inclusion data free hi h)
  omega

#print axioms anise_original

end FiveSeedForest
