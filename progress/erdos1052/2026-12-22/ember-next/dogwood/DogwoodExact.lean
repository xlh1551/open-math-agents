import DogwoodOrders

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem dog_order_iff (pos : b < x) (w : ℕ) :
    (x ≡ b [MOD 2^w]) ↔ w ≤ padicValNat 2 (x-b) := by
  rw [←padicValNat_dvd_iff_le (by omega : x-b≠0),←Nat.modEq_iff_dvd' pos.le]
  exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩

theorem dog_same (xp : b<x) (yp : c<y) (width : padicValNat 2 (x-b)<t)
    (eq : ∀ w≤t, (x ≡ b [MOD 2^w]) ↔ (y ≡ c [MOD 2^w])) :
    padicValNat 2 (x-b)=padicValNat 2 (y-c) := by
  apply Nat.le_antisymm
  · exact dog_le yp ((eq _ width.le).mp ((dog_order_iff xp _).mpr le_rfl))
  have high := eq (padicValNat 2 (x-b)+1) width
  rw [dog_order_iff xp,dog_order_iff yp] at high
  omega

theorem dog_coincide (bad : PoppyBad e d) (side : 2*bayWidth d≤e)
    (gap : e+4-4*bayHeight d ≤ e-2*bayWidth d) (qp : 1<q)
    (inv : q*d ≡ 1 [MOD 2^(e-2*bayWidth d)]) :
    let u := e-2*bayWidth d
    let g := e+4-4*bayHeight d
    4*padicValNat 2 (d-1)<u+g ∧ padicValNat 2 (d-1)=padicValNat 2 (q-1) := by
  intro u g
  have dp := (quill_facts bad).1.one_lt
  have top := dog_unit bad side gap ((dog_order_iff dp _).mpr le_rfl)
  exact ⟨top,dog_same dp qp (show padicValNat 2 (d-1)<u by unfold u;omega)
    (fun _ hw => (dog_match inv hw).symm)⟩

#print axioms dog_order_iff
#print axioms dog_same
#print axioms dog_coincide

end FiveSeedForest
