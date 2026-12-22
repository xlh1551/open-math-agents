import DillOdd

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem dill_table (odd : u%2=1) (small : u≤27) :
    dillCheck u ((u+25)/2)=true := by
  have cases : u=1 ∨ u=3 ∨ u=5 ∨ u=7 ∨ u=9 ∨ u=11 ∨ u=13 ∨ u=15 ∨ u=17 ∨ u=19 ∨ u=21 ∨ u=23 ∨ u=25 ∨ u=27 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact dill_check_first
  · exact dill_u3
  · exact dill_u5
  · exact dill_u7
  · exact dill_u9
  · exact dill_u11
  · exact dill_u13
  · exact dill_u15
  · exact dill_u17
  · exact dill_u19
  · exact dill_u21
  · exact dill_u23
  · exact dill_u25
  · exact dill_u27

theorem dill_exclude (H : KalmiaSide e d j h u q C)
    (eight : d%8=1) (ivy : Ivy (d-1)) (ou : u%2=1)
    (large : 311≤j) (small : u≤27) (cap : q<2^((u+25)/2)) : False := by
  have checks := dill_table ou small
  rw [dillCheck,Bool.and_eq_true] at checks
  rcases H with ⟨_,L⟩|⟨_,f,a,r,U⟩
  · have ne := dill_ne L.main L.big L.below L.near eight (by omega : 1≤u) (by omega)
      (Or.inr ⟨rfl,rfl⟩)
    exact dill_run L.main eight ivy cap ne large (by omega) (by omega) checks.2
  have main : 1*d^2+2^u ≡ d*q [MOD 2^j] := by rw [one_mul,r];exact U.main
  have ne := dill_ne main U.big U.below U.near eight (by omega : 1≤u) (by omega)
    (Or.inl ⟨rfl,rfl⟩)
  exact dill_run main eight ivy cap ne large (by omega) (by omega) checks.1

#print axioms dill_table
#print axioms dill_exclude

end FiveSeedForest
