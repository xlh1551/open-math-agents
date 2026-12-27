import DigitalisBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s : ℕ} {S : Finset ℕ} {b : Bool}

-- Prime certificates adapted from FiveNoFiveNewLevels.
theorem dgt_prime160201 : Nat.Prime 160201 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=18) (fs:=[(2,3),(3,2),(5,2),(89,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

theorem dgt_prime11534473 : Nat.Prime 11534473 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=24) (fs:=[(2,3),(3,2),(160201,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · exact dgt_prime160201

theorem dgt_prime692068381 : Nat.Prime 692068381 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=30) (fs:=[(2,2),(3,1),(5,1),(11534473,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · exact dgt_prime11534473

theorem dgt_prime2383 : Nat.Prime 2383 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=12) (fs:=[(2,1),(3,1),(397,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1

theorem dgt_prime652943 : Nat.Prime 652943 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=20) (fs:=[(2,1),(137,1),(2383,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · exact dgt_prime2383

theorem dgt_prime8745518543 : Nat.Prime 8745518543 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=34) (fs:=[(2,1),(37,1),(181,1),(652943,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · exact dgt_prime652943

theorem dgt_prime268662329640961 : Nat.Prime 268662329640961 := by
  apply FermatIndexClosure.prime_certificate (a:=23) (fuel:=48) (fs:=[(2,11),(3,1),(5,1),(8745518543,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · exact dgt_prime8745518543

theorem dgt_prime6761 : Nat.Prime 6761 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=13) (fs:=[(2,3),(5,1),(13,2)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1

theorem dgt_prime25759 : Nat.Prime 25759 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=15) (fs:=[(2,1),(3,5),(53,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1

theorem dgt_prime6279254532097 : Nat.Prime 6279254532097 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=43) (fs:=[(2,13),(3,1),(7,1),(13,1),(109,1),(25759,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact dgt_prime25759

-- The level witnesses below are from FiveNoFiveLevels1, FiveNoFiveLevels2,
-- FiveNoFiveExtraLevels and FiveNoFiveNewLevels.
theorem dgt_19 (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (sm : 19 ∈ S) : 8192 ∣ n.factorization 19 := by
  have first := crd_cover D sm
  have level := deu_lift D large (mem_erase.mpr ⟨by decide, sm⟩)
  have k : 1024 ∣ n.factorization 19 := cst_lift level (by decide : 2191178753 ∣ 19^512+1)
    (cne_avoid D first (by decide) (by decide))
  have l : 2048 ∣ n.factorization 19 := by
    apply cst_lift k (by decide : 18433 ∣ 19^1024+1)
    intro hit
    obtain ⟨mid, x⟩ := cne_jump D first (by norm_num : Nat.Prime 18433) (by decide) hit
    obtain ⟨last, y⟩ := cne_jump D mid (by norm_num : Nat.Prime 709) (by decide) (by rw [x]; decide)
    exact cne_avoid D last (v:=5) (by decide) (by decide) (by rw [y]; decide)
  have u : 4096 ∣ n.factorization 19 := cst_lift l (by decide : 286721 ∣ 19^2048+1)
    (cne_avoid D first (by decide) (by decide))
  exact cst_lift u (by decide : 3141385388033 ∣ 19^4096+1)
    (cne_avoid D first (by decide) (by decide))

theorem dgt_53 (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (sm : 53 ∈ S) : 8192 ∣ n.factorization 53 := by
  have first := crd_cover D sm
  have level := deu_lift D large (mem_erase.mpr ⟨by decide, sm⟩)
  have k : 1024 ∣ n.factorization 53 := cst_lift level (by decide : 25601 ∣ 53^512+1)
    (cne_avoid D first (by decide) (by decide))
  have l : 2048 ∣ n.factorization 53 := by
    apply cst_lift k (by decide : 268662329640961 ∣ 53^1024+1)
    intro hit
    obtain ⟨mid, x⟩ := cne_jump D first dgt_prime268662329640961 (by decide) hit
    obtain ⟨last, y⟩ := cne_jump D mid dgt_prime692068381 (by decide) (by rw [x]; decide)
    exact cne_avoid D last (v:=71) (by decide) (by decide) (by rw [y]; decide)
  have u : 4096 ∣ n.factorization 53 := cst_lift l (by decide : 25995071489 ∣ 53^2048+1)
    (cne_avoid D first (by decide) (by decide))
  apply cst_lift u (by decide : 6279254532097 ∣ 53^4096+1)
  intro hit
  obtain ⟨mid, x⟩ := cne_jump D first dgt_prime6279254532097 (by decide) hit
  exact cne_avoid D mid (v:=6761) (by decide) (by decide) (by rw [x]; decide)

theorem dgt_79 (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (sm : 79 ∈ S) : 4096 ∣ n.factorization 79 := by
  have first := crd_cover D sm
  have level := deu_lift D large (mem_erase.mpr ⟨by decide, sm⟩)
  have k : 1024 ∣ n.factorization 79 := cst_lift level (by decide : 3259445249 ∣ 79^512+1)
    (cne_avoid D first (by decide) (by decide))
  have l : 2048 ∣ n.factorization 79 := by
    apply cst_lift k (by decide : 1652737 ∣ 79^1024+1)
    intro hit
    have pr : Nat.Prime 1652737 := by
      apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=21)
        (fs:=[(2,11),(3,1),(269,1)]) (by decide) (by decide) ?_
        (by decide +kernel) (by decide +kernel)
      intro u mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl|rfl|rfl <;> norm_num1
    obtain ⟨mid, x⟩ := cne_jump D first pr (by decide) hit
    exact cne_avoid D mid (v:=71) (by decide) (by decide) (by rw [x]; decide)
  exact cst_lift l (by decide : 4476929 ∣ 79^2048+1)
    (cne_avoid D first (by decide) (by decide))

def dgtExp (s : ℕ) := if s = 11 then 2048 else if s = 17 then 512
    else if s = 79 then 4096 else 8192

theorem dgt_height (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (shape : S = crlLabels 53) :
    2^(if b then 108544 else 114688) < ∏ p ∈ cynH S b, crdPower n p := by
  have lower (s : ℕ) (sm : s ∈ cynH S b) : s^dgtExp s ≤ crdPower n s := by
    have mem := cyn_sub S b sm
    apply cin_height D mem
    have choices : s = 11 ∨ s = 17 ∨ s = 19 ∨ s = 53 ∨ s = 79 := by
      rw [shape] at mem
      simpa only [crlLabels, mem_insert, mem_singleton] using mem
    rcases choices with rfl|rfl|rfl|rfl|rfl
    · apply cne_extra D
      by_contra miss
      rw [cynH, if_pos (hb.mpr miss)] at sm
      exact notMem_erase _ _ sm
    · exact deu_lift D large (mem_erase.mpr ⟨by decide, mem⟩)
    · exact dgt_19 D large mem
    · exact dgt_53 D large mem
    exact dgt_79 D large mem
  apply lt_of_lt_of_le _ (prod_le_prod' lower)
  rw [shape]
  cases b <;> decide +kernel

theorem dgt_eight (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (shape : S = crlLabels 53)
    (cap : padicValNat 2 n+1-charge (sourceForest n S 2) 2 ≤ 62) :
    8 ≤ (deuBig n S).card := by
  by_contra! bad
  obtain ⟨A, B, bp, bound, eq⟩ := deu_coeff D ha cap
  have few : (cynH S b ∪ deuBig n S).card ≤ 16 := by
    apply (card_union_le _ _).trans
    rw [cyn_card D]
    split <;> omega
  have upper := dgt_size D large hb bp few eq
  have limit : 16*B ≤ 2^614 := (Nat.mul_le_mul_left 16 bound).trans (by decide)
  have count : 2^(deuBig n S).card ≤ 128 :=
    Nat.pow_le_pow_right Nat.zero_lt_two (show (deuBig n S).card ≤ 7 by omega)
  apply (dgt_height D large hb shape).not_ge
  exact upper.trans ((Nat.pow_le_pow_left limit _).trans
    ((Nat.pow_le_pow_right (by positivity) count).trans (by split <;> decide)))

#print axioms dgt_prime160201
#print axioms dgt_prime11534473
#print axioms dgt_prime692068381
#print axioms dgt_prime2383
#print axioms dgt_prime652943
#print axioms dgt_prime8745518543
#print axioms dgt_prime268662329640961
#print axioms dgt_prime6761
#print axioms dgt_prime25759
#print axioms dgt_prime6279254532097
#print axioms dgt_19
#print axioms dgt_53
#print axioms dgt_79
#print axioms dgt_height
#print axioms dgt_eight

end FiveSeedForest
