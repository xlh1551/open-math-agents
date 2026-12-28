import Kerria41Complete
import EchinopsComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2000000

variable {n A B k h : ℕ} {S H P : Finset ℕ}

/-- The four repeated bases other than 11 survive either cancellation.
Compare their product in blocks of 256 before raising to the full powers. -/
theorem kdn_height (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (inc : H ⊆ S) (core : {17,19,53,79} ⊆ H) :
    2^1564160 < ∏ p ∈ H, (crdPower n p+1) := by
  let F := fun p => crdPower n p+1
  have sm : ({17,19,53,79} : Finset ℕ) ⊆ S := core.trans inc
  have s17 : 17 ∈ S := sm (by decide)
  have s19 : 19 ∈ S := sm (by decide)
  have s53 : 53 ∈ S := sm (by decide)
  have s79 : 79 ∈ S := sm (by decide)
  have a : 17^512 ≤ F 17 := (cin_height D s17
    (deu_lift D large (mem_erase.mpr ⟨by decide, s17⟩))).trans (Nat.le_succ _)
  have b : 19^8192 ≤ F 19 := (cin_height D s19 (dgt_19 D large s19)).trans (Nat.le_succ _)
  have c : 53^262144 ≤ F 53 := (cin_height D s53 (euc_level D large s53)).trans (Nat.le_succ _)
  have d : 79^4096 ≤ F 79 := (cin_height D s79 (dgt_79 D large s79)).trans (Nat.le_succ _)
  have val : (∏ p ∈ ({17,19,53,79} : Finset ℕ), F p) =
      F 17 * (F 19 * (F 53 * F 79)) := by
    rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide), prod_singleton]
  have lo : (2:ℕ)^6110 < 17^2 * (19^32 * (53^1024 * 79^16)) := by decide +kernel
  calc
    2^1564160 = ((2:ℕ)^6110)^256 := pow_mul 2 6110 256
    _ < (17^2 * (19^32 * (53^1024 * 79^16)))^256 :=
      Nat.pow_lt_pow_left lo (by decide)
    _ = 17^512 * (19^8192 * (53^262144 * 79^4096)) := by
      rw [mul_pow, mul_pow, mul_pow, ←pow_mul, ←pow_mul, ←pow_mul, ←pow_mul]
    _ ≤ ∏ p ∈ ({17,19,53,79} : Finset ℕ), F p := by
      rw [val]
      exact Nat.mul_le_mul a (Nat.mul_le_mul b (Nat.mul_le_mul c d))
    _ ≤ ∏ p ∈ H, F p := Nat.le_of_dvd (prod_pos fun _ _ => Nat.succ_pos _)
      (prod_dvd_prod_of_subset _ _ F core)

/-- A normalized integer balance suffices. Only the ordinary factors in
P require squaring, regardless of the omitted ordinary factors. -/
theorem kdn_bound (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (inc : H ⊆ S) (core : {17,19,53,79} ⊆ H)
    (sub : P ⊆ crdOutside n S \ S) (bp : 0 < B) (count : P.card ≤ k)
    (eq : A * (∏ p ∈ H ∪ P, (crdPower n p+1)) = B * ∏ p ∈ H ∪ P, crdPower n p) :
    2^1564160 < ((5+k)*B)^(2^k) := by
  let x := crdPower n
  have out (p : ℕ) (pm : p ∈ P) := (mem_sdiff.mp (sub pm)).2
  have dis : Disjoint H P := disjoint_left.mpr fun p hm pm => out p pm (inc hm)
  have allsub : H ∪ P ⊆ crdOutside n S := union_subset
    (fun _ pm => crd_cover D (inc pm)) (sub.trans sdiff_subset)
  have pos (p : ℕ) (pm : p ∈ H ∪ P) : 0 < x p := crd_pos n (allsub pm)
  have safe (q : ℕ) (_ : q ∈ H ∪ P) (sm : q ∈ S) (p : ℕ) (pm : p ∈ H ∪ P)
      (le : x q ≤ x p) := euc_safe D large shape sm (allsub pm) le
  have size : (H ∪ P).card ≤ 5+k := (card_union_le _ _).trans (Nat.add_le_add
    ((card_le_card inc).trans (show S.card ≤ 5 by rw [shape]; decide)) count)
  have bound := dgt_bound (H ∪ P) x pos bp size safe eq
  have diff : (H ∪ P) \ S = P := by
    ext p
    constructor
    · intro m
      obtain ⟨pm, miss⟩ := mem_sdiff.mp m
      exact (mem_union.mp pm).resolve_left fun h => miss (inc h)
    intro m
    exact mem_sdiff.mpr ⟨mem_union.mpr (Or.inr m), out p m⟩
  rw [diff] at bound
  have co : Nat.Coprime (∏ p ∈ H, (x p+1)) (∏ p ∈ H, x p) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p pm
    apply Nat.coprime_prod_right_iff.mpr
    intro q qm
    exact (((D.repeated q).mp (inc qm)).1.coprime_iff_not_dvd.mpr
      (euc_avoid D large shape (inc pm) (inc qm))).symm.pow_right _
  have hit : (∏ p ∈ H, (x p+1)) ∣ B * ∏ p ∈ P, x p := by
    apply co.dvd_of_dvd_mul_right
    rw [mul_assoc, mul_comm (∏ p ∈ P, x p), ←prod_union dis, ←eq, prod_union dis]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have pp : 0 < ∏ p ∈ P, x p := prod_pos fun _ m => pos _ (mem_union.mpr (Or.inr m))
  calc
    2^1564160 < ∏ p ∈ H, (x p+1) := kdn_height D large inc core
    _ ≤ B * ∏ p ∈ P, x p := Nat.le_of_dvd (Nat.mul_pos bp pp) hit
    _ ≤ (5+k)*B * ((5+k)*B)^(2^P.card-1) :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by omega)) bound
    _ = ((5+k)*B)^(2^P.card) := by rw [←pow_succ', Nat.sub_add_cancel (Nat.two_pow_pos P.card)]
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right Nat.zero_lt_two count)

/-- Small numerical side conditions. The sixteenth powers allow for the
fractional bit cost of the factor 5+k. -/
def kdnFits (h k : ℕ) : Prop :=
  (5+k)^16 ≤ 2^70 ∧ (70+16*h)*2^k ≤ 16*1564160

theorem kdn_count (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (inc : H ⊆ S) (core : {17,19,53,79} ⊆ H)
    (sub : P ⊆ crdOutside n S \ S) (bp : 0 < B)
    (eq : A * (∏ p ∈ H ∪ P, (crdPower n p+1)) = B * ∏ p ∈ H ∪ P, crdPower n p)
    (cap : B ≤ 2^h) (fit : kdnFits h k) : k < P.card := by
  by_contra! few
  have high := kdn_bound D large shape inc core sub bp few eq
  have low : ((5+k)*B)^16 ≤ 2^(70+16*h) := by
    rw [mul_pow, pow_add, mul_comm 16 h, pow_mul]
    exact Nat.mul_le_mul fit.1 (Nat.pow_le_pow_left cap 16)
  apply (Nat.pow_lt_pow_left high (by decide : (16:ℕ) ≠ 0)).not_ge
  calc
    (((5+k)*B)^(2^k))^16 = (((5+k)*B)^16)^(2^k) := by rw [←pow_mul, mul_comm (2^k), pow_mul]
    _ ≤ (2^(70+16*h))^(2^k) := Nat.pow_le_pow_left low _
    _ = 2^((70+16*h)*2^k) := (pow_mul _ _ _).symm
    _ ≤ 2^(16*1564160) := Nat.pow_le_pow_right Nat.zero_lt_two fit.2
    _ = ((2:ℕ)^1564160)^16 := by rw [mul_comm 16, pow_mul]

theorem kdn_thresholds :
    kdnFits 759 11 ∧ kdnFits 377 12 ∧ kdnFits 186 13 ∧
    kdnFits 91 14 ∧ kdnFits 43 15 := by
  unfold kdnFits
  decide +kernel

#print axioms kdn_height
#print axioms kdn_bound
#print axioms kdn_count
#print axioms kdn_thresholds

end FiveSeedForest
