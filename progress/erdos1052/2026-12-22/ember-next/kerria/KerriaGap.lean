import KerriaFactor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kerria_prime_gap (par : g%16=e%16) (more : g≠e%16)
    (hp : h.Prime) (grade : g+4*h=e+4) (_cap : g+12≤Nat.log 2 e)
    (big : 361≤e) :
    ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ ¬p∣e-e%16 ∧ e%16+4*p+4≤g := by
  have grow := (nerine_growth big).2
  let b := 4*(g/16)-1
  have form : g=e%16+4*b+4 := by unfold b;omega
  have phase : b%4=3 := by unfold b;omega
  obtain ⟨p,pp,z,dv⟩ := kerria_factor phase
  have le := Nat.le_of_dvd (by omega : 0<b) dv
  refine ⟨p,pp,z,?_,by omega⟩
  intro hit
  rw [show e-e%16=4*(h+b) by omega] at hit
  rcases pp.dvd_mul.mp hit with four|sum
  · have := Nat.le_of_dvd (by decide : 0<4) four
    have : p=3 := by omega
    subst p
    omega
  have ph := (Nat.dvd_add_left dv).mp sum
  have := hp.eq_one_or_self_of_dvd p ph
  omega

open FiveNoFive FiveSuccessorCatalog

theorem kerria_failure {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    let e := padicValNat 2 n
    let g := e+4-4*bayHeight d
    (g=e%16 ∧ 3≤g ∧ g%3≠2 ∧ JasminePossible e g) ∨
    ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ ¬p∣e-e%16 ∧ e%16+4*p+4≤g ∧
      2^(e%16+4*p+16)≤e := by
  intro e g
  obtain ⟨par,three,cap,_,_,_,possible,_⟩ := jasmine_failure D free bad
  have ht := fern_candidate D free
  have big := cassia_failure D free bad
  by_cases stop : g=e%16
  · exact Or.inl ⟨stop,by unfold g;omega,three,possible⟩
  obtain ⟨p,pp,z,no,le⟩ := kerria_prime_gap par stop (camellia_leaf D free).2.1
    (by omega) cap (by omega)
  right
  unfold g e
  exact ⟨p,pp,z,no,le,(Nat.pow_le_pow_right (by decide : 0<2)
    (show e%16+4*p+16≤Nat.log 2 e by unfold e;omega)).trans
    (Nat.pow_log_le_self 2 (by omega))⟩

#print axioms kerria_prime_gap
#print axioms kerria_failure

end FiveSeedForest
