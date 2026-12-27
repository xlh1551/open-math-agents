import DeutziaCancel

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s A B p q : ℕ} {S U : Finset ℕ} {b : Bool}

/-- Two successive least factors of the reduced exact product. -/
theorem deu_pair (x : ℕ → ℕ) (pos : ∀ p ∈ U, 0 < x p)
    (two : 2 ≤ U.card) (few : U.card ≤ 11)
    (bp : 0 < B) (bound : B ≤ 2^610)
    (eq : A * (∏ r ∈ U, (x r+1)) = B * ∏ r ∈ U, x r) :
    ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ x p * x q ≤ 2^1900 := by
  obtain ⟨p, pm, low⟩ := U.exists_min_image x (card_pos.mp (by omega))
  obtain ⟨lt, _, gap⟩ := crd_min U x bp pm low eq
  have first : x p ≤ 2^614 := calc
    _ ≤ x p+1 := Nat.le_succ _
    _ ≤ (B-A)*(x p+1) := Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt lt)
    _ ≤ U.card*B := gap
    _ ≤ _ := (Nat.mul_le_mul few bound).trans (by decide)
  have split : A*(x p+1)*(∏ r ∈ U.erase p, (x r+1)) = B*x p*∏ r ∈ U.erase p, x r := by
    rw [mul_assoc, mul_assoc B, mul_prod_erase U (fun r => x r+1) pm, mul_prod_erase U x pm]
    exact eq
  have card := card_erase_add_one pm
  have small : (U.erase p).card ≤ 10 := by omega
  obtain ⟨q, qm, lowq⟩ := (U.erase p).exists_min_image x (card_pos.mp (by omega))
  obtain ⟨ltq, _, gapq⟩ := crd_min (U.erase p) x (Nat.mul_pos bp (pos p pm)) qm lowq split
  have second : x q ≤ 2^1228 := calc
    _ ≤ x q+1 := Nat.le_succ _
    _ ≤ (B*x p-A*(x p+1))*(x q+1) := Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt ltq)
    _ ≤ (U.erase p).card*(B*x p) := gapq
    _ ≤ _ := (Nat.mul_le_mul small (Nat.mul_le_mul bound first)).trans (by decide)
  exact ⟨p, pm, q, mem_of_mem_erase qm, (mem_erase.mp qm).1.symm,
    (Nat.mul_le_mul first second).trans (by decide)⟩

/-- Even if both exceptional factors supply the same shift, their product
and all small suppliers together are insufficient. -/
theorem deu_supplier (D : Data n S) (sm : s ∈ S) (high : 256 ∣ n.factorization s)
    (height : 2^2048 ≤ crdPower n s)
    (pm : p ∈ deuBig n S) (qm : q ∈ deuBig n S) (ne : p ≠ q)
    (bound : crdPower n p * crdPower n q ≤ 2^1900) :
    ∃ r ∈ deuBig n S \ {p,q}, r ∣ crdPower n s+1 := by
  let O := crdOutside n S
  let F := crdPower n s+1
  let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
  let I := O.filter fun r => r ∣ F
  have pr (r : ℕ) (rm : r ∈ O) : r.Prime :=
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp rm).1
  obtain ⟨sub, _, _, eq⟩ := crd_range D
  have div : F ∣ 2^m * ∏ r ∈ O, crdPower n r := by
    rw [←eq]
    exact dvd_mul_of_dvd_right
      (dvd_prod_of_mem (fun r => crdPower n r+1) (sub sm)) _
  have hit : F ∣ 2 * ∏ r ∈ I, crdPower n r := cypd_strip D sm high (crs_supply O pr div)
  have pos : 0 < ∏ r ∈ I, crdPower n r :=
    prod_pos fun _ h => crd_pos n (mem_filter.mp h).1
  have up := Nat.le_of_dvd (Nat.mul_pos Nat.zero_lt_two pos) hit
  obtain ⟨po, ph⟩ := mem_filter.mp pm
  obtain ⟨qo, qh⟩ := mem_filter.mp qm
  rw [(crl_plain D (mem_sdiff.mp po).1 (mem_sdiff.mp po).2).1,
    (crl_plain D (mem_sdiff.mp qo).1 (mem_sdiff.mp qo).2).1] at bound
  by_contra! bad
  have pool : I ⊆ insert p (insert q cynPool) := by
    intro r rm
    obtain ⟨ro, rh⟩ := mem_filter.mp rm
    by_cases lo : r < 58000
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr
        ⟨cypd_pool D high ro rh (lo.trans (by decide)), lo⟩))
    have big : r ∈ deuBig n S := mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨ro, fun rs => crs_avoid D high rs rh⟩, le_of_not_gt lo⟩
    have pair : r ∈ ({p,q} : Finset ℕ) := by
      by_contra miss
      exact bad r (mem_sdiff.mpr ⟨big, miss⟩) rh
    rcases mem_insert.mp pair with h|h
    · exact mem_insert.mpr (Or.inl h)
    exact mem_insert_of_mem (mem_insert.mpr (Or.inl (mem_singleton.mp h)))
  have positive (r : ℕ) (rm : r ∈ insert p (insert q cynPool)) : 1 ≤ r := by
    rcases mem_insert.mp rm with rfl|h
    · omega
    rcases mem_insert.mp h with rfl|h
    · omega
    exact cyn_pool.1 r h
  have noP : p ∉ cynPool := fun h => ph.not_gt (mem_filter.mp h).2
  have noQ : q ∉ cynPool := fun h => qh.not_gt (mem_filter.mp h).2
  have limit : (∏ r ∈ I, crdPower n r) ≤ 2^1900 * 2^144 := calc
    _ = ∏ r ∈ I, r := by
      apply prod_congr rfl
      intro r rm
      obtain ⟨ro, rh⟩ := mem_filter.mp rm
      exact (crl_plain D ro (fun rs => crs_avoid D high rs rh)).1
    _ ≤ ∏ r ∈ insert p (insert q cynPool), r := prod_le_prod_of_subset_of_one_le' pool
      (fun r rm _ => positive r rm)
    _ = p*q*(∏ r ∈ cynPool, r) := by
      rw [prod_insert (by simp [ne, noP] : p ∉ insert q cynPool), prod_insert noQ, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul bound cyn_pool.2.le
  exact (Nat.lt_succ_of_le height).not_ge
    (up.trans ((Nat.mul_le_mul_left 2 limit).trans (by decide)))

/-- Two more large ordinary primes than high bases are forced in the
outside set. No specific choice of roots enters the argument. -/
theorem deu_many (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (cap : padicValNat 2 n+1-charge (sourceForest n S 2) 2 ≤ 62) :
    (cynH S b).card + 2 ≤ (deuBig n S).card := by
  let H := cynH S b
  let P := deuBig n S
  let U := H ∪ P
  have size : 4 ≤ H.card ∧ H.card ≤ 5 := by
    unfold H
    rw [cyn_card D]
    split <;> decide
  by_contra! bad
  change P.card < H.card+2 at bad
  have few : U.card ≤ 11 := (card_union_le H P).trans (by omega)
  have two : 2 ≤ U.card := (show 2 ≤ H.card by omega).trans (card_le_card subset_union_left)
  have pos (r : ℕ) (rm : r ∈ U) := crd_pos n (deu_sub D b rm)
  obtain ⟨A, B, bp, bound, eq⟩ := deu_coeff D ha cap
  obtain ⟨p, pm, q, qm, ne, pair⟩ := deu_pair (crdPower n) pos two few bp bound eq
  have keep (r : ℕ) (rm : r ∈ U) (le : crdPower n r ≤ 2^1900) : r ∈ P := by
    rcases mem_union.mp rm with h|h
    · exact ((by decide : ¬2^2048 ≤ 2^1900) ((deu_height D large hb h).trans le)).elim
    exact h
  have po := keep p pm ((Nat.le_mul_of_pos_right _ (pos q qm)).trans pair)
  have qo := keep q qm ((Nat.le_mul_of_pos_left _ (pos p pm)).trans pair)
  have sub : H ⊆ S := cyn_sub S b
  choose! f mem hit using fun s (sm : s ∈ H) =>
    deu_supplier D (sub sm) (cyn_tall D large hb sm).1 (deu_height D large hb sm) po qo ne pair
  have inj : Set.InjOn f ↑H := by
    intro s sm t tm same
    obtain ⟨fm, out⟩ := mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp (mem s sm)).1).1
    apply crs_distinct D (sub sm) (sub tm) fm out (hit s sm)
    rw [same]
    exact hit t tm
  have cover : H.image f ⊆ P \ {p,q} := by
    intro r rm
    obtain ⟨s, sm, rfl⟩ := mem_image.mp rm
    exact mem s sm
  have count := card_le_card cover
  rw [card_image_of_injOn inj] at count
  have inc : ({p,q} : Finset ℕ) ⊆ P := insert_subset po (singleton_subset_iff.mpr qo)
  have total := card_sdiff_add_card_eq_card inc
  rw [card_insert_of_notMem (by simpa using ne : p ∉ ({q} : Finset ℕ)), card_singleton] at total
  omega

#print axioms deu_pair
#print axioms deu_supplier
#print axioms deu_many

end FiveSeedForest
