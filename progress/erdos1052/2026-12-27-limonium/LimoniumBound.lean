import LimoniumFailure
import LimoniumDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem lmn_tail_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (lo : 2*i≤elmDistance (padicValNat 2 n) (2*bayWidth d)-23)
    (le : elmDistance (padicValNat 2 n) (2*bayWidth d)≤R)
    (large : p%2^R∉lmnTiny R) (clear : p%2^R∉lmnTail R i (R-i)) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  obtain ⟨j,eq,hit⟩ := lmn_failure D free pp fac bad le large
  exact clear (lmn_tail_mem (by omega) (by omega) hit)

theorem lmn_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (le : elmDistance (padicValNat 2 n) (2*bayWidth d)≤R)
    (clear : p%2^R∉lmnExceptions R) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 :=
  lmn_tail_height (i:=0) D free pp fac (by omega) le
    (fun h => clear (mem_union_right _ h)) (fun h => clear (mem_union_left _ h))

theorem lmn_uniform (R : ℕ) (pos : 1≤R) :
    ∃ G : Finset ℕ, 9705*2^(R-1)≤10000*G.card ∧ (∀ r∈G, r<2^R ∧ Odd r) ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d p : ℕ), Data n S → CamelliaFree n S d →
        p.Prime → padicValNat 2 n=p^2 → elmDistance (padicValNat 2 n) (2*bayWidth d)≤R →
        p%2^R∈G → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  refine ⟨lmnGood R,lmn_density pos,?_,?_⟩
  · intro r hr
    obtain ⟨lt,odd,_⟩ := (lmn_good_iff pos).mp hr
    exact ⟨lt,odd⟩
  intro n S d p D free pp fac le hr
  exact lmn_height D free pp fac le ((lmn_good_iff pos).mp hr).2.2

#print axioms lmn_tail_height
#print axioms lmn_height
#print axioms lmn_uniform

end FiveSeedForest
