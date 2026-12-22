import MuscariBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def MuGain (e j u g k q : ℕ) : Prop :=
  ∀ {P Q r : ℕ}, MuWeight P Q q k g → 0<Q →
    2^r*Q^(j/u-1)≤P^(j/u-1) → 2*u^2+12*u*r<(3*e+u)*g

theorem mu_data (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (gap : g=e+4-4*bayHeight d) (large : 2*g<u) :
    223*u<e ∧ ∃ k q, Sweetpea e d (bayWidth d) (bayHeight d) u g k q ∧
      MuGain e (bayWidth d) u g k q := by
  obtain ⟨_,_,_,_,_,more⟩ := hb_data bad dist gap
  obtain ⟨_,k,q,_,_,_,_,_,_,_,P,_⟩ := more large
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have res := D.residue
  have high : 524288≤padicValNat 2 n := by
    by_contra! lt
    exact fail.not_ge (jasmine_pointwise D free (by omega))
  have close := ((iris_candidate D free).resolve_left fail.not_ge).2.2.2.2.1 high
  rw [←dist] at close
  refine ⟨close,k,q,P,?_⟩
  intro A B r wt bp saving
  exact mu_sweet P (Nat.odd_iff.mpr (by omega)) (lantana_near D free fail) large wt bp saving

#print axioms mu_data

end FiveSeedForest
