import CastorSound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p : ℕ} {S : Finset ℕ}

theorem ctl_floor (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 3)
    (mem : p ∈ crdOutside n S) (seven : p ≠ 7) : 30 < crdPower n p := by
  by_cases eq : p = 17
  · subst p
    obtain ⟨_, _, _, _, _, _, _, lo, _⟩ := csr_chain D large cost
    omega
  by_cases small : crdPower n p < 2^50
  · obtain ⟨out, same, pr, res⟩ := csr_plain D large cost mem eq small
    have th : p ≠ 13 := by
      intro h
      exact (cst_exception D large cost).2.2.2
        (h ▸ Nat.dvd_of_mem_primeFactors (mem_sdiff.mp mem).1)
    have nineteen : p ≠ 19 := by
      rintro rfl
      exact out (by rcases D.shape with e|e <;> rw [e] <;> decide)
    have twentyfive : p ≠ 25 := by rintro rfl; norm_num at pr
    have lo := pr.two_le
    omega
  omega

theorem ctl_exclude (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    oddCost S (sourceForest n S 2) ≠ 3 := by
  intro cost
  let T := sourceForest n S 2
  let M := aubOdd S T
  let m := padicValNat 2 n+1-charge T 2
  let xs : List ℕ := [7,157,41761]
  obtain ⟨t, ht, shape, pair⟩ := crl_start D large cost
  have test : ctlTest t M m := ctl_table ht pair
  obtain ⟨b17, b7, b157, b41761, x7, x157, x41761, _, cases⟩ := csr_chain D large cost
  have sub : xs.toFinset ⊆ crdOutside n S := by
    simp only [xs, List.toFinset_cons, List.toFinset_nil]
    exact insert_subset b7 (insert_subset b157 (insert_subset b41761 (empty_subset _)))
  have small : ∀ p ∈ xs.toFinset, crdPower n p < 2^50 := by
    simp [xs, x7, x157, x41761]
  have shift : (∏ p ∈ xs.toFinset, (crdPower n p+1)) = 8*(158*41762) := by
    simp [xs, x7, x157, x41761]
  have prod : (∏ p ∈ xs.toFinset, crdPower n p) = 7*(157*41761) := by
    simp [xs, x7, x157, x41761]
  have pay : 2^5 ∣ ∏ p ∈ xs.toFinset, (crdPower n p+1) := by
    rw [shift]
    decide
  have last : ∀ p ∈ crdOutside n S \ xs.toFinset, 30 < crdPower n p := by
    intro p h
    obtain ⟨po, miss⟩ := mem_sdiff.mp h
    exact ctl_floor D large cost po (by rintro rfl; exact miss (by unfold xs; decide))
  by_cases tall : 2^50 ≤ crdPower n 17
  · have live := ctl_sound D large cost shape ht 12 (w:=1)
      (Or.inr ⟨rfl, tall⟩) sub small pay last
    dsimp only at live
    rw [shift, prod] at live
    exact live test.1
  have value : crdPower n 17 ∈ ([17^4, 17^12] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact cases.imp_right (fun h => h.resolve_right tall)
  have sub' : (17::xs).toFinset ⊆ crdOutside n S := by
    rw [List.toFinset_cons]
    exact insert_subset b17 sub
  have small' : ∀ p ∈ (17::xs).toFinset, crdPower n p < 2^50 := by
    rw [List.toFinset_cons]
    intro p h
    rcases mem_insert.mp h with rfl|h
    · exact lt_of_not_ge tall
    exact small p h
  have last' : ∀ p ∈ crdOutside n S \ (17::xs).toFinset, 30 < crdPower n p := by
    rw [List.toFinset_cons]
    intro p h
    obtain ⟨po, miss⟩ := mem_sdiff.mp h
    exact last p (mem_sdiff.mpr ⟨po, fun a => miss (mem_insert_of_mem a)⟩)
  have fresh : 17 ∉ xs.toFinset := by unfold xs; decide
  have pay' : 2^6 ∣ ∏ p ∈ (17::xs).toFinset, (crdPower n p+1) := by
    rw [List.toFinset_cons, prod_insert fresh, show (2:ℕ)^6 = 2*2^5 by decide]
    exact mul_dvd_mul (even_iff_two_dvd.mp (crd_odd b17).add_one) pay
  have live := ctl_sound D large cost shape ht 12 (w:=2) (xs:=17::xs)
    (Or.inl ⟨rfl, by simp⟩) sub' small' pay' last'
  dsimp only at live
  rw [List.toFinset_cons, prod_insert fresh, prod_insert fresh, shift, prod,
    mul_comm (crdPower n 17+1), mul_comm (crdPower n 17), ←mul_assoc _ _ (crdPower n 17+1),
    ←mul_assoc _ _ (crdPower n 17)] at live
  have good := test.2 (crdPower n 17) value
  exact live good

#print axioms ctl_floor
#print axioms ctl_exclude

end FiveSeedForest
