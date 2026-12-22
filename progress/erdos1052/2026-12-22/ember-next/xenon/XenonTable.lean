import XenonPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem xenon_reduce (e u : ℕ) : xenonK (e%120) (u%8)=xenonK e u := by
  unfold xenonK xenonTerm xenonSign
  rw [Nat.mod_mod,Nat.mod_mod,show e%120%8=e%8 by omega,show e%120%4=e%4 by omega]

theorem xenon_table (res : e%6=1) (five : e%5≠0) (ou : u%2=1) :
    let k := xenonK e u
    (e%8=1 → k=90) ∧
    (e%8=3 → (k=6 ∧ ((u%8=1 ∧ e%120=91) ∨ (u%8=3 ∧ e%120=43) ∨
      (u%8=5 ∧ e%120=67))) ∨ 30≤k) ∧
    (e%8=5 → (k=10 ∧ u%4=3) ∨ k=50) ∧
    (e%8=7 → (k=14 ∧ u%8=7 ∧ e%120=7) ∨
      (k=22 ∧ ((u%8=1 ∧ e%120=31) ∨ (u%8=5 ∧ e%120=103))) ∨ 38≤k) := by
  have test : ∀ i : Fin 120, i.val%6=1 → i.val%5≠0 → ∀ j : Fin 8, j.val%2=1 →
      let e := i.val
      let u := j.val
      let k := xenonK e u
      (e%8=1 → k=90) ∧
    (e%8=3 → (k=6 ∧ ((u%8=1 ∧ e%120=91) ∨ (u%8=3 ∧ e%120=43) ∨
      (u%8=5 ∧ e%120=67))) ∨ 30≤k) ∧
    (e%8=5 → (k=10 ∧ u%4=3) ∨ k=50) ∧
    (e%8=7 → (k=14 ∧ u%8=7 ∧ e%120=7) ∨
      (k=22 ∧ ((u%8=1 ∧ e%120=31) ∨ (u%8=5 ∧ e%120=103))) ∨ 38≤k) := by decide +kernel
  have aux := test ⟨e%120,Nat.mod_lt _ (by decide)⟩ (by dsimp;omega) (by dsimp;omega)
    ⟨u%8,Nat.mod_lt _ (by decide)⟩ (by dsimp;omega)
  dsimp only at aux
  rw [xenon_reduce,show e%120%8=e%8 by omega,show u%8%4=u%4 by omega,
    Nat.mod_mod,Nat.mod_mod] at aux
  exact aux

#print axioms xenon_reduce
#print axioms xenon_table

end FiveSeedForest
