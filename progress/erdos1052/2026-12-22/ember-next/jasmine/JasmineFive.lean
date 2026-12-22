import JasminePointwise

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem jasmine_five {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (small : padicValNat 2 n<2^21) :
    let e := padicValNat 2 n
    let h := bayHeight d
    524599≤e ∧
      ((e+1=4*h ∧ (e%240=163 ∨ e%240=211) ∧ h%12=5) ∨
       (e=4*h+3 ∧ (e%240=7 ∨ e%240=151 ∨ e%240=199) ∧ h%12=1)) := by
  intro e h
  have big : 524599≤e := by
    by_contra! lt
    exact (Nat.not_le.mpr bad) (jasmine_pointwise D free lt)
  refine ⟨big,?_⟩
  rcases jasmine_frontier D free bad small with first|⟨eq,phase,hp⟩
  · exact Or.inl first
  refine Or.inr ⟨eq,?_,hp⟩
  change e%48=7 at phase
  have five : e%5≠0 := fun z => no_five_index D (Nat.dvd_of_mod_eq_zero z)
  have skip : e%80≠23 := by
    intro v
    have := ((jasmine_seven D free v).resolve_left (Nat.not_le.mpr bad)).1
    omega
  have test : ∀ t : Fin 240, t.val%48=7 → t.val%5≠0 → t.val%80≠23 →
      t.val=7 ∨ t.val=151 ∨ t.val=199 := by decide +kernel
  apply test ⟨e%240,Nat.mod_lt _ (by decide)⟩ <;> dsimp only <;> omega

#print axioms jasmine_five

end FiveSeedForest
