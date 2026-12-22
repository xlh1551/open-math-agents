import FreesiaWitness

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ} {r : ℤ}

theorem freesia_edge (H : FreesiaWitness e d j h u v m q r) (edge : u≤Nat.log 2 e+2) :
    Nat.log 2 e<u ∧ e%4=1 ∧ r%2=1 ∧ (q:ℤ)+2*e=1+2*(2^v-r)^2 := by
  have c := H.cap
  have gap := H.gap
  have time := H.time
  have bound := (Nat.pow_le_pow_right (by decide : 0<2) (show m≤Nat.log 2 e by omega)).trans
    (Nat.pow_log_le_self 2 (show e≠0 by have := H.large;omega))
  rw [time]
  exact freesia_multiple H.large H.odd (by omega) (by omega) H.sm
    (H.upper.trans_le bound) H.eight H.val H.ne

theorem freesia_failure (bad : PoppyBad e d) (res : (2:ℤ)^(e/2) ≡ r [ZMOD e])
    (sm : |r|≤180) :
    2*bayWidth d+Nat.log 2 e<e ∧
    (e≤2*bayWidth d+Nat.log 2 e+2 → e%4=1 ∧ r%2=1) := by
  obtain ⟨v,m,q,H⟩ := freesia_witness bad res sm
  have gap := freesia_gap bad res sm
  by_cases edge : e≤2*bayWidth d+Nat.log 2 e+2
  · obtain ⟨lt,he,hr,_⟩ := freesia_edge H (by omega)
    exact ⟨by omega,fun _ => ⟨he,hr⟩⟩
  omega

theorem freesia_result (D : Data n S) (free : CamelliaFree n S d)
    (res : (2:ℤ)^(padicValNat 2 n/2) ≡ r [ZMOD padicValNat 2 n]) (sm : |r|≤180) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let s := Nat.log 2 e
    (e≤2*j+s ∨ (e≤2*j+s+2 ∧ (e%4≠1 ∨ r%2≠1))) →
      4*bayHeight d+s≤e+15 := by
  intro e j s near
  by_contra! fail
  obtain ⟨gt,cond⟩ := freesia_failure ⟨n,S,D,free,rfl,fail⟩ res sm
  unfold s j e at *
  omega

#print axioms freesia_edge
#print axioms freesia_failure
#print axioms freesia_result

end FiveSeedForest
