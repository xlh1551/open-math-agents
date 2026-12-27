import CyclamenComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s p m X : ℕ} {S L : Finset ℕ} {b : Bool}

/-- The odd part of a high shift has no need of any binary places. -/
theorem cypd_strip (D : Data n S) (sm : s ∈ S) (high : 256 ∣ n.factorization s)
    (hit : crdPower n s+1 ∣ 2^m * X) : crdPower n s+1 ∣ 2 * X := by
  have square : Nat.ModEq 4 (s^2) 1 := by
    rcases ctr_cases D sm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have res : crdPower n s % 4 = 1 := by
    obtain ⟨u, eq⟩ := (by decide : 2 ∣ 256).trans high
    have step := square.pow u
    rw [←pow_mul, ←eq, one_pow] at step
    exact step
  let y := (crdPower n s+1)/2
  have eq : crdPower n s+1 = 2*y := by unfold y; omega
  have odd : Odd y := Nat.odd_iff.mpr (by omega)
  have dv : y ∣ 2^m * X := (show y ∣ crdPower n s+1 by rw [eq]; exact dvd_mul_left _ _).trans hit
  rw [eq]
  exact Nat.mul_dvd_mul_left _ (((Nat.coprime_two_right.mpr odd).pow_right m).dvd_of_dvd_mul_left dv)

/-- Every ordinary factor of the high shift is 1 modulo both 512 and 6.
There are only 170 possibilities below 2^18 before testing divisors. -/
def cypdPool : Finset ℕ :=
  (((List.range 170).map fun j => 1536*(j+1)+1).filter cspSieve).toFinset

theorem cypd_size : cypdPool.card = 58 := by decide +kernel

theorem cypd_pool (D : Data n S) (high : 256 ∣ n.factorization s)
    (pm : p ∈ crdOutside n S) (ph : p ∣ crdPower n s+1) (small : p < 2^18) :
    p ∈ cypdPool := by
  have out : p ∉ S := fun ps => crs_avoid D high ps ph
  have res := (crl_plain D pm out).2.2
  have pr := Nat.prime_of_mem_primeFactors (mem_sdiff.mp pm).1
  have order := crs_order (s := s) pr (by omega) high ph
  have low := pr.one_lt
  have both : 1536 ∣ p-1 := by omega
  obtain ⟨j, eq⟩ := both
  have bound : j - 1 < 170 := by omega
  have value : 1536*(j-1+1)+1 = p := by omega
  exact List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨j-1, List.mem_range.mpr bound, value⟩, csp_sieve pr⟩)

/-- A high repeated base forces a large ordinary supplier at every odd
cost. The sieve bounds the product of all possible small suppliers. -/
theorem cypd_root (D : Data n S) (sm : s ∈ S) (high : 256 ∣ n.factorization s)
    (height : 2^1045 ≤ crdPower n s) :
    ∃ q ∈ crdOutside n S, q ∉ S ∧ 2^18 ≤ q ∧ q ∣ crdPower n s+1 := by
  let O := crdOutside n S
  let F := crdPower n s+1
  let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
  let L := O.filter fun p => p ∣ F
  have pr (p : ℕ) (pm : p ∈ O) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp pm).1
  obtain ⟨sub, _, _, eq⟩ := crd_range D
  have div : F ∣ 2^m * ∏ p ∈ O, crdPower n p := by
    rw [←eq]
    exact dvd_mul_of_dvd_right
      (dvd_prod_of_mem (fun p => crdPower n p+1) (sub sm)) _
  have hit : F ∣ 2 * ∏ p ∈ L, crdPower n p := cypd_strip D sm high (crs_supply O pr div)
  by_contra! bad
  have small (p : ℕ) (pm : p ∈ L) : p < 2^18 := by
    obtain ⟨po, ph⟩ := mem_filter.mp pm
    have out : p ∉ S := fun ps => crs_avoid D high ps ph
    exact lt_of_not_ge fun ge => bad p po out ge ph
  have pool : L ⊆ cypdPool := fun p pm =>
    cypd_pool D high (mem_filter.mp pm).1 (mem_filter.mp pm).2 (small p pm)
  have count : L.card ≤ 58 := (card_le_card pool).trans cypd_size.le
  have nz : 0 < ∏ p ∈ L, crdPower n p :=
    prod_pos (fun _ pm => crd_pos n (mem_filter.mp pm).1)
  have limit : (∏ p ∈ L, crdPower n p) ≤ (2^18)^58 := calc
    _ ≤ ∏ _p ∈ L, (2:ℕ)^18 := by
      apply prod_le_prod'
      intro p pm
      obtain ⟨po, ph⟩ := mem_filter.mp pm
      rw [(crl_plain D po (fun ps => crs_avoid D high ps ph)).1]
      exact (small p pm).le
    _ = (2^18)^L.card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) count
  have up := (Nat.le_of_dvd (Nat.mul_pos Nat.zero_lt_two nz) hit).trans
    (Nat.mul_le_mul_left 2 limit)
  exact (Nat.lt_succ_of_le height).not_ge (up.trans (by decide))

def cypdRoots (n : ℕ) (S : Finset ℕ) (b : Bool) (L : Finset ℕ) : Prop :=
  cypRoots n S b L ∧ ∀ p ∈ L, 2^18 ≤ p

theorem cypd_select (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    ∃ L, cypdRoots n S b L := by
  let H := if b then S.erase 11 else S
  have sub : H ⊆ S := by
    unfold H
    split
    · exact erase_subset _ _
    exact Subset.rfl
  have num : H.card = (if b then 4 else 5) := by
    unfold H
    rcases D.shape with e|e <;> rw [e] <;> cases b <;> decide
  have tall (s : ℕ) (sm : s ∈ H) :
      256 ∣ n.factorization s ∧ 2^1045 ≤ crdPower n s := by
    by_cases eq : s = 11
    · subst s
      have four : 4 ∣ n.factorization 11 := by
        by_contra miss
        rw [show H = S.erase 11 from if_pos (hb.mpr miss)] at sm
        exact notMem_erase _ _ sm
      have dv := cne_bridge D four
      exact ⟨(by decide : 256 ∣ 512).trans dv, (by decide : 2^1045 ≤ 11^512).trans
        (cin_height D (sub sm) dv)⟩
    have mem : s ∈ S.erase 11 := mem_erase.mpr ⟨eq, sub sm⟩
    exact ⟨(clv_complete D large).2.2 s mem, (by decide : 2^1045 ≤ 17^256).trans
      (csm_height D large mem)⟩
  choose! f mem out big hit using fun s (sm : s ∈ H) =>
    cypd_root D (sub sm) (tall s sm).1 (tall s sm).2
  have inj : Set.InjOn f ↑H := by
    intro s sm t tm same
    apply crs_distinct D (sub sm) (sub tm) (mem s sm) (out s sm) (hit s sm)
    rw [same]
    exact hit t tm
  refine ⟨H.image f, ⟨(card_image_of_injOn inj).trans num, ?_⟩, ?_⟩
  · intro q qm
    obtain ⟨s, sm, rfl⟩ := mem_image.mp qm
    exact ⟨mem s sm, out s sm, (by decide : 90000 ≤ 2^18).trans (big s sm), s, sub sm, hit s sm⟩
  intro q qm
  obtain ⟨s, sm, rfl⟩ := mem_image.mp qm
  exact big s sm

#print axioms cypd_strip
#print axioms cypd_size
#print axioms cypd_pool
#print axioms cypd_root
#print axioms cypd_select

end FiveSeedForest
