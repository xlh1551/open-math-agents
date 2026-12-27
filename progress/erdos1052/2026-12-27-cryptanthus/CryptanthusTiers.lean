import CryptanthusKeys

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n i j q s : ℕ} {S F E V : Finset ℕ} {a : Bool}

def cypFilter (F : Finset ℕ) (d : List (ℕ × ℚ)) :=
  d.filter fun x => decide (x.1 / 3 ∉ F)

/-- Deleting witnesses never decreases the first price, and the new
list still meets the ordering and positivity conditions. -/
theorem cyp_good (F : Finset ℕ) {d : List (ℕ × ℚ)} (good : cftGood cruLater d = true) :
    cftGood cruLater (cypFilter F d) = true ∧
    cftFirst cruLater d ≤ cftFirst cruLater (cypFilter F d) := by
  induction d with
  | nil => exact ⟨good, le_rfl⟩
  | cons x d ih =>
    obtain ⟨⟨pos, le⟩, rest⟩ := cft_cons good
    obtain ⟨ordered, first⟩ := ih rest
    by_cases hit : x.1 / 3 ∈ F
    · rw [show cypFilter F (x :: d) = cypFilter F d by simp [cypFilter, hit]]
      exact ⟨ordered, le.trans first⟩
    rw [show cypFilter F (x :: d) = x :: cypFilter F d by simp [cypFilter, hit]]
    refine ⟨?_, le_rfl⟩
    rw [cftGood, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨pos, le.trans first⟩, ordered⟩

theorem cyp_price (d : List (ℕ × ℚ)) (miss : q / 3 ∉ F) :
    cftPrice cruLater (cypFilter F d) q = cftPrice cruLater d q := by
  induction d with
  | nil => rfl
  | cons x d ih =>
    by_cases hit : x.1 / 3 ∈ F
    · have ne : q ≠ x.1 := fun eq => miss (eq.symm ▸ hit)
      rw [show cypFilter F (x :: d) = cypFilter F d by simp [cypFilter, hit]]
      simp only [cftPrice, if_neg ne, ih]
    rw [show cypFilter F (x :: d) = x :: cypFilter F d by simp [cypFilter, hit]]
    simp only [cftPrice, ih]

def cypPairs (V : Finset ℕ) (a : Bool) (s : ℕ) : Finset (Σ _q : ℕ, ℕ) :=
  V.sigma (fun q => range (cruMult a q s))

def cypCode (p : Σ _q : ℕ, ℕ) := 3*p.1 + p.2

theorem cyp_decode {p : Σ _q : ℕ, ℕ} (h : p ∈ cypPairs V a s) :
    p.1 ∈ V ∧ cypCode p / 3 = p.1 := by
  obtain ⟨m, le⟩ := mem_sigma.mp h
  have lt : p.2 < 3 := (mem_range.mp le).trans_le (crc_three _ _ _)
  exact ⟨m, by unfold cypCode; omega⟩

theorem cyp_codes (V : Finset ℕ) (a : Bool) (s : ℕ) :
    Set.InjOn cypCode ↑(cypPairs V a s) := by
  rintro ⟨q, k⟩ hk ⟨r, l⟩ hl eq
  have same : q = r := (cyp_decode hk).2.symm.trans
    ((congrArg (· / 3) eq).trans (cyp_decode hl).2)
  change 3*q+k = 3*r+l at eq
  have ij : k = l := by omega
  rw [same, ij]

def cypWeight (S : Finset ℕ) (a : Bool) (i : ℕ) (F : Finset ℕ) (h : ℕ → ℕ) : ℚ :=
  ∏ s ∈ S, cftCost cruLater (cypFilter F (cruTiers S a i s)) (h s)

theorem cyp_group (D : Data n S) (hi : i ≤ 2) (sm : s ∈ S)
    (rest : ∀ q ∈ V, q ∉ F) (budget : cypDebit a V s ≤ j) :
    cftCost cruLater (cypFilter F (cruTiers S a i s)) j ≤
      ∏ q ∈ V, ∏ k ∈ range (cruMult a q s), cruPrice S a i s (3*q+k) := by
  let U := cypPairs V a s
  have inj := cyp_codes V a s
  have good := (cyp_good F (cru_table D a hi sm)).1
  have bound : (U.image cypCode).card ≤ j := by
    rw [card_image_of_injOn inj]
    simpa only [U, cypPairs, card_sigma, card_range, cypDebit] using budget
  have entry (k : ℕ) (km : k ∈ U.image cypCode) :
      cftPrice cruLater (cypFilter F (cruTiers S a i s)) k ≤ cruPrice S a i s k := by
    obtain ⟨p, pm, rfl⟩ := mem_image.mp km
    obtain ⟨m, eq⟩ := cyp_decode pm
    exact (cyp_price _ (by rw [eq]; exact rest _ m)).le
  have pay := cft_product good entry
  rw [prod_image inj] at pay
  unfold U cypPairs at pay
  rw [prod_sigma] at pay
  exact (cft_anti good bound).trans pay

theorem cyp_entry (D : Data n S) (hi : i ≤ 2) (h : q ∈ cypKeys n S a)
    (miss : q ∉ cwlFlags) :
    (∏ s ∈ S, ∏ j ∈ range (cruMult a q s), cruPrice S a i s (3*q+j)) ≤ cruValue i q := by
  obtain ⟨p, pm, rfl⟩ := mem_image.mp h
  exact crc_entry D a hi pm (Or.inr fun hit => miss ((cwl_flags a hit).symm ▸ hit))

theorem cyp_weight (D : Data n S) (hi : i ≤ 2) (h : ℕ → ℕ)
    (sub : V ⊆ cypKeys n S a) (flags : cwlFlags ⊆ F) (rest : ∀ q ∈ V, q ∉ F)
    (budget : ∀ s ∈ S, cypDebit a V s ≤ h s) :
    cypWeight S a i F h ≤ ∏ q ∈ V, cruValue i q := by
  let P := fun s q => ∏ k ∈ range (cruMult a q s), cruPrice S a i s (3*q+k)
  have by_label (s : ℕ) (sm : s ∈ S) :
      cftCost cruLater (cypFilter F (cruTiers S a i s)) (h s) ≤ ∏ q ∈ V, P s q :=
    cyp_group D hi sm rest (budget s sm)
  have by_terminal (q : ℕ) (qm : q ∈ V) : (∏ s ∈ S, P s q) ≤ cruValue i q :=
    cyp_entry D hi (sub qm) (fun m => rest q qm (flags m))
  calc
    _ ≤ ∏ s ∈ S, ∏ q ∈ V, P s q :=
      prod_le_prod (fun _ sm => (cft_pos (cyp_good F (cru_table D a hi sm)).1 _).le) by_label
    _ = ∏ q ∈ V, ∏ s ∈ S, P s q := prod_comm
    _ ≤ _ := prod_le_prod (fun _ _ => prod_nonneg fun _ sm =>
      prod_nonneg fun _ _ => (crc_unit D a hi sm _).1) by_terminal

theorem cyp_rest (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hi : i ≤ 2)
    (flags : cwlFlags ⊆ F) (eq : E = cypKeys n S a ∩ F)
    (h : ℕ → ℕ) (correct : ∀ s ∈ S, h s = charge (sourceForest n S 2) s) :
    cypWeight S a i F (fun s => h s - cypDebit a E s) ≤
      ∏ q ∈ cypKeys n S a \ E, cruValue i q := by
  have sub : E ⊆ cypKeys n S a := by rw [eq]; exact inter_subset_left
  apply cyp_weight D hi _ sdiff_subset flags
  · intro q qm
    obtain ⟨m, out⟩ := mem_sdiff.mp qm
    rw [eq] at out
    exact fun hit => out (mem_inter.mpr ⟨m, hit⟩)
  intro s sm
  have le := cyp_count D large ha sm sub
  rw [correct s sm]
  omega

theorem cyp_paid (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : a = true ↔ n.factorization 11 = 2) (hi : i ≤ 2)
    (flags : cwlFlags ⊆ F) (eq : E = cypKeys n S a ∩ F)
    (h : ℕ → ℕ) (correct : ∀ s ∈ S, h s = charge (sourceForest n S 2) s) :
    (∏ q ∈ E, cruValue i q) * cypWeight S a i F (fun s => h s - cypDebit a E s) ≤
      ∏ q ∈ cypKeys n S a, cruValue i q := by
  have sub : E ⊆ cypKeys n S a := by rw [eq]; exact inter_subset_left
  have pos : 0 ≤ ∏ q ∈ E, cruValue i q := by
    apply prod_nonneg
    intro q qm
    obtain ⟨p, pm, rfl⟩ := mem_image.mp (sub qm)
    have lo := (cis_left D pm).1.one_lt
    rw [cruValue]
    split
    · exact (cwl_pos a lo).le
    exact (cwl_a_pos a lo).le
  apply le_trans (mul_le_mul_of_nonneg_left (cyp_rest D large ha hi flags eq h correct) pos)
  rw [mul_comm, prod_sdiff sub]

#print axioms cyp_good
#print axioms cyp_price
#print axioms cyp_decode
#print axioms cyp_codes
#print axioms cyp_group
#print axioms cyp_entry
#print axioms cyp_weight
#print axioms cyp_rest
#print axioms cyp_paid

end FiveSeedForest
