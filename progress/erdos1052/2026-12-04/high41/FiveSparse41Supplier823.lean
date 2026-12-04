import FiveSparse41Supplier823Scan
import FiveSparse41Forces823
import FiveHigh41SupplierRoots

namespace FiveNoFive

open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option profiler true

/-- The checked low-prime cover only allows one supplier of 823 below
110281, and that prime would be a second ordinary supplier of 13. -/
theorem sparse41_supplier823_lower {n p : ℕ} {S : Finset ℕ}
    (D : Data n S) (shape : S={11,17,19,41,79})
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (pm : p∈ordinary n S)
    (supplies : 823∣p+1) : 110281≤p := by
  by_contra notLarge
  have low : p<110281 := Nat.lt_of_not_ge notLarge
  have member : p∈small (ordinary n S) 524287 :=
    mem_filter.mpr ⟨pm,low.le.trans (by decide : 110281≤524287)⟩
  have inside : p∈high41Keep.toFinset := high41_cover D (shape.trans (by decide)) big h13 member
  have rows := List.all_eq_true.mp supplier823Rows p (List.mem_toFinset.mp inside)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at rows
  have eq : p=21397 := by
    rcases rows with (miss|tooLarge)|eq
    · exact (miss (Nat.mod_eq_zero_of_dvd supplies)).elim
    · exact (notLarge tooLarge).elim
    · exact eq
  obtain ⟨_,_,_,_,_,_,d103,_,_,_⟩ := ten_forced D big h13
  have pay13 : 13∣p+1 := by rw [eq]; decide
  have old : p=103 :=
    ordinary_owner D (by norm_num1 : Nat.Prime 13) (by decide)
      (outside_actual D (by decide)) (by norm_num1 : Nat.Prime 103) (by decide)
      (outside_actual D (by decide)) d103 (by decide) p pm pay13
  exact (by decide : 21397≠103) (eq.symm.trans old)

theorem sparse41_supplier823 {n : ℕ} {S : Finset ℕ}
    (D : Data n S) (shape : S={11,17,19,41,79})
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) :
    ∃! p : ℕ, p∈ordinary n S ∧ 823∣p+1 ∧ 110281≤p := by
  obtain ⟨p,⟨pm,pays⟩,unique⟩ := high41_small_ordinary_supplier D shape big h13
    (by norm_num1 : Nat.Prime 823) (by decide) (outside_actual D (by decide))
    (FiveSparse41.forced823 D shape big h13) (by decide) (by decide) (by decide) (by decide)
  exact ⟨p,⟨pm,pays,sparse41_supplier823_lower D shape big h13 pm pays⟩,
    fun r hr => unique r ⟨hr.1,hr.2.1⟩⟩

theorem sparse41_supplier_of_103 {n p : ℕ} {S : Finset ℕ}
    (D : Data n S) (shape : S={11,17,19,41,79})
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (pm : p∈ordinary n S)
    (supplies : 103∣p+1) : p=823 :=
  ordinary_owner D (by norm_num1 : Nat.Prime 103) (by decide)
    (outside_actual D (by decide)) (by norm_num1 : Nat.Prime 823) (by decide)
    (outside_actual D (by decide)) (FiveSparse41.forced823 D shape big h13)
    (by decide) p pm supplies

#print axioms sparse41_supplier823
#print axioms sparse41_supplier_of_103

end FiveNoFive
