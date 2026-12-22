import XenonTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem xenon_small (W : XenonWitness e d j h u q k) (ep : e.Prime) (res : e%6=1)
    (short : u≤Nat.log 2 e+4) :
    (k=6 ∧ ((u%8=1 ∧ e%120=91) ∨ (u%8=3 ∧ e%120=43) ∨ (u%8=5 ∧ e%120=67))) ∨
    (k=10 ∧ e%8=5 ∧ u%4=3) ∨ (k=14 ∧ e%120=7 ∧ u%8=7) := by
  have ou : u%2=1 := by have := W.lower.split;omega
  have five : e%5≠0 := by
    intro bad
    have := (Nat.dvd_prime ep).mp (Nat.dvd_of_mod_eq_zero bad : 5∣e)
    omega
  have tab := xenon_table res five ou
  dsimp only at tab
  have eq := (xenon_unique W ep.pos (by omega)).1
  rw [←eq] at tab
  have cap := xenon_limit W ep.pos short
  obtain ⟨one,three,five',seven⟩ := tab
  rcases (show e%8=1 ∨ e%8=3 ∨ e%8=5 ∨ e%8=7 by omega) with r|r|r|r
  · have := one r;omega
  · exact Or.inl ((three r).resolve_right (by omega))
  · obtain ⟨a,b⟩ := (five' r).resolve_right (by omega)
    exact Or.inr (Or.inl ⟨a,r,b⟩)
  obtain ⟨a,b,c⟩ := (seven r).resolve_right (by omega)
  exact Or.inr (Or.inr ⟨a,c,b⟩)

theorem xenon_range {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    u≤Nat.log 2 e+4 → 4*h+Nat.log 2 e≤e+15 ∨
      (2*j<e ∧ ((u%8=1 ∧ e%120=91) ∨ (u%8=3 ∧ e%120=43) ∨ (u%8=5 ∧ e%120=67) ∨
       (e%8=5 ∧ u%4=3) ∨ (e%120=7 ∧ u%8=7))) := by
  intro e j h u short
  rcases xenon_witness D free ep with ok|⟨side,q,k,W⟩
  · exact Or.inl ok
  have tab := xenon_small W ep D.residue short
  exact Or.inr ⟨side,by tauto⟩

#print axioms xenon_small
#print axioms xenon_range

end FiveSeedForest
