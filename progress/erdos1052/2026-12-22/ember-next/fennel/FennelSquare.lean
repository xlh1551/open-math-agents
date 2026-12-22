import FennelExclude

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem fennel_failure {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) (pp : p.Prime) (fac : padicValNat 2 n=p^2) :
    let e := padicValNat 2 n
    73≤e+4-4*bayHeight d ∧ 2^85≤e := by
  intro e
  obtain ⟨m,t,f,x,q,H⟩ := endive_data D free bad upper
  obtain ⟨_,gap,lo,_⟩ :=
    ((nerine_failure D free pp fac).resolve_left (Nat.not_le.mpr bad)).2 upper
  obtain ⟨large,_,_,_,_,cap,phase,_⟩ :=
    (gardenia_data D free).resolve_left (Nat.not_le.mpr bad)
  have op : Odd p := pp.odd_of_ne_two (by intro eq;rw [eq] at fac;omega)
  have ee : e%8=1 := by unfold e;rw [fac];exact nerine_eight op
  have oh := H.odd
  have grade := H.grade
  have size : 73≤e+4-4*bayHeight d := by
    by_contra! sm
    have choices : padicValNat 2 n+4-4*bayHeight d=49 ∨
        padicValNat 2 n+4-4*bayHeight d=57 ∨ padicValNat 2 n+4-4*bayHeight d=65 := by
      unfold e at sm ee
      omega
    rcases choices with a|b|c
    · exact fennel_exclude H (Or.inl a) lo
    · exact fennel_exclude H (Or.inr b) lo
    rw [c] at phase
    exact phase rfl
  unfold e at size ⊢
  exact ⟨size,(Nat.pow_le_pow_right (by decide : 0<2) (show 85≤Nat.log 2 (padicValNat 2 n) by omega)).trans
    (Nat.pow_log_le_self 2 (by omega))⟩

theorem fennel_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (upper : padicValNat 2 n<2*bayWidth d) (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (small : padicValNat 2 n<2^85) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  exact small.not_ge (fennel_failure D free bad upper pp fac).2

#print axioms fennel_failure
#print axioms fennel_height

end FiveSeedForest
