import TarragonExact

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem tarragon_period (odd : Odd Q) (pp : p.Prime) (pq : p∣Q)
    (large : padicValNat p (2^Nat.totient Q-1)≤n) :
    ∃ L F : ℕ, Q^n*F+1=2^L ∧ ¬p∣F := by
  have lp := Nat.totient_pos.mpr odd.pos
  have hit := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr odd)
  have high := one_lt_pow₀ (by decide : (1:ℕ)<2) lp.ne'
  exact tarragon_exact odd lp ((Nat.modEq_iff_dvd' high.le).mp hit.symm) pp pq large

theorem tarragon_bound (odd : Odd Q) (pp : p.Prime) (pq : p∣Q) (np : 0<n)
    (large : padicValNat p (2^Nat.totient Q-1)≤n) (B : ℕ) :
    ∃ K : ℕ, ∀ (e d i w : ℕ) (β : ℤ), PoppyBad e d → p<2^bayHeight d-1 →
      ¬(p:ℤ)∣β → β.natAbs≤B →
      (Q:ℤ)^n*(((d-1)/2^i:ℕ):ℤ) ≡ β [ZMOD (2:ℤ)^w] → w<K := by
  obtain ⟨L,F,base,nof⟩ := tarragon_period odd pp pq large
  refine ⟨L*(p*(2*B)+1)*p,?_⟩
  intro e d i w β bad small unit bd md
  have pd : p∣Q^n := pq.trans (dvd_pow_self _ np.ne')
  apply saffron_bad (i:=i) bad pp (tarragon_odd odd pp pq) small (odd.pow) base pd nof unit bd
  push_cast
  exact md

#print axioms tarragon_period
#print axioms tarragon_bound

end FiveSeedForest
