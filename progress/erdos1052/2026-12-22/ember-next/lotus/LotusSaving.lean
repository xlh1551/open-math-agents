import LotusPhase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem lotus_missing {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (phase : padicValNat 2 n%16=1) (high : 3*padicValNat 2 n+40≤13*bayHeight d) :
    ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ ¬p∣padicValNat 2 n-1 ∧ 4*bayHeight d+4*p+1≤padicValNat 2 n := by
  let e := padicValNat 2 n
  let h := bayHeight d
  let b := (e-1)/4-h
  have hp : h.Prime := (camellia_leaf D free).2.1
  have res : h%4=1 := lotus_phase D free high
  have ht : 4*h≤e+1 := fern_candidate D free
  change e%16=1 at phase
  change 3*e+40≤13*h at high
  have grade : e-1=4*(h+b) := by unfold b;omega
  have z : b%4=3 := by unfold b;omega
  obtain ⟨p,pp,v,dv⟩ := kerria_factor z
  have le := Nat.le_of_dvd (by omega : 0<b) dv
  change ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ ¬p∣e-1 ∧ 4*h+4*p+1≤e
  refine ⟨p,pp,v,?_,by omega⟩
  intro hit
  rw [grade] at hit
  rcases pp.dvd_mul.mp hit with four|sum
  · have := Nat.le_of_dvd (by decide : 0<4) four
    have : p=3 := by omega
    subst p
    omega
  have := hp.eq_one_or_self_of_dvd p ((Nat.dvd_add_left dv).mp sum)
  omega

theorem lotus_bound {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (div : 16*kerriaQ y∣padicValNat 2 n-1) :
    let e := padicValNat 2 n
    let h := bayHeight d
    13*h<3*e+40 ∨ 4*h+4*y+5≤e := by
  intro e h
  rcases lt_or_ge (13*h) (3*e+40) with low|high
  · exact Or.inl low
  have mod := (dvd_mul_right 16 (kerriaQ y)).trans div
  have phase : padicValNat 2 n%16=1 := by have := D.residue;omega
  obtain ⟨p,pp,v,no,le⟩ := lotus_missing D free phase high
  have gt : y<p := by
    by_contra! small
    exact no ((kerria_dvd pp v small).trans ((dvd_mul_left _ _).trans div))
  right
  unfold e h
  omega

theorem lotus_saving {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (div : 16*kerriaQ y∣padicValNat 2 n-1) (big : 52*y+225≤padicValNat 2 n) :
    4*bayHeight d+4*y+5≤padicValNat 2 n := by
  rcases lotus_bound D free div with low|hit
  · omega
  exact hit

#print axioms lotus_missing
#print axioms lotus_bound
#print axioms lotus_saving

end FiveSeedForest
