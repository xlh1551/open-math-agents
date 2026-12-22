import UmberPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def UmberRough (b y : ℕ) : Prop := 0<y ∧ ∀p : ℕ, p.Prime → p∣y → 2^b<p

noncomputable def umberSet (N b : ℕ) : Finset ℕ :=
  (range (N+1)).filter (UmberRough b)

noncomputable def umberDiv (y b : ℕ) : Finset ℕ :=
  (umberSet y b).filter (·∣y)

theorem umber_mem : y∈umberSet N b ↔ y≤N ∧ UmberRough b y := by
  simp only [umberSet,mem_filter,mem_range,Nat.lt_succ_iff]

theorem umber_div (pos : 0<y) : z∈umberDiv y b ↔ UmberRough b z ∧ z∣y := by
  rw [umberDiv,mem_filter,umber_mem]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨Nat.le_of_dvd pos h.2,h.1⟩,h.2⟩⟩

theorem umber_down (h : UmberRough b y) (dv : z∣y) : UmberRough b z :=
  ⟨Nat.pos_of_dvd_of_pos dv h.1,fun p pr hit => h.2 p pr (hit.trans dv)⟩

theorem umber_unit (pos : 0<y) (no : ∀p : ℕ, p.Prime → p∣y → p≤2^b) :
    (umberDiv y b).card≤1 := by
  apply card_le_one_iff_subset_singleton.mpr
  refine ⟨1,?_⟩
  intro z mem
  obtain ⟨rz,dv⟩ := (umber_div pos).mp mem
  apply mem_singleton.mpr
  by_contra ne
  have hp := Nat.minFac_prime ne
  exact (rz.2 _ hp (Nat.minFac_dvd z)).not_ge (no _ hp ((Nat.minFac_dvd z).trans dv))

#print axioms umber_mem
#print axioms umber_div
#print axioms umber_down
#print axioms umber_unit

end FiveSeedForest
