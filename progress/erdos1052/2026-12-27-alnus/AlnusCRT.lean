import AlnusBox

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

-- Coordinatewise version of zephyr_local_product from ZephyrProduct.
theorem aln_period_prod {S : Finset ℕ} {f : ℕ → ℕ × ℕ → ℚ}
    (per : ∀ p ∈ S, AlnPeriodic p (f p)) :
    AlnPeriodic (∏ p ∈ S, p) (fun z => ∏ p ∈ S, f p z) := by
  intro x y hx hy
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have dvd := Finset.dvd_prod_of_mem (fun q : ℕ ↦ q) hp
  exact per p hp (hx.of_dvd dvd) (hy.of_dvd dvd)

theorem aln_combine {p M : ℕ} {f g : ℕ × ℕ → ℚ} (hp : 0 < p) (hM : 0 < M)
    (co : Nat.Coprime p M) (fp : AlnPeriodic p f) (gm : AlnPeriodic M g) :
    ∑ z ∈ alnBox (p*M), f z * g z = (∑ z ∈ alnBox p, f z) * (∑ z ∈ alnBox M, g z) := by
  let reduce (q : ℕ) (z : ℕ × ℕ) : ℕ × ℕ := (z.1 % q, z.2 % q)
  let splitResidues (z : ℕ × ℕ) := (reduce p z, reduce M z)
  have reduce_mem (q : ℕ) (hq : 0 < q) (z : ℕ × ℕ) : reduce q z ∈ alnBox q :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq),
      Finset.mem_range.mpr (Nat.mod_lt _ hq)⟩
  have box_lt {q : ℕ} {z : ℕ × ℕ} (hz : z ∈ alnBox q) : z.1 < q ∧ z.2 < q := by
    simpa only [alnBox, Finset.mem_product, Finset.mem_range] using hz
  have inject : Set.InjOn splitResidues (alnBox (p*M) : Set (ℕ × ℕ)) := by
    intro a ha b hb heq
    have ep := congrArg Prod.fst heq
    have eM := congrArg Prod.snd heq
    have e1 : a.1 ≡ b.1 [MOD (p*M)] := (Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨congrArg Prod.fst ep, congrArg Prod.fst eM⟩
    have e2 : a.2 ≡ b.2 [MOD (p*M)] := (Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨congrArg Prod.snd ep, congrArg Prod.snd eM⟩
    obtain ⟨ha1, ha2⟩ := box_lt ha
    obtain ⟨hb1, hb2⟩ := box_lt hb
    exact Prod.ext (e1.eq_of_lt_of_lt ha1 hb1) (e2.eq_of_lt_of_lt ha2 hb2)
  have image : (alnBox (p*M)).image splitResidues = alnBox p ×ˢ alnBox M := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_product.mpr ⟨reduce_mem p hp z, reduce_mem M hM z⟩
    · rw [Finset.card_image_of_injOn inject]
      have size : (alnBox p ×ˢ alnBox M).card = (alnBox (p*M)).card := by
        simp only [alnBox, Finset.card_product, Finset.card_range]
        ac_rfl
      exact size.le
  calc
    ∑ z ∈ alnBox (p*M), f z * g z =
        ∑ z ∈ alnBox (p*M), f (splitResidues z).1 * g (splitResidues z).2 := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hf : f z = f (reduce p z) := fp (Nat.mod_modEq z.1 p).symm (Nat.mod_modEq z.2 p).symm
      have hg : g z = g (reduce M z) := gm (Nat.mod_modEq z.1 M).symm (Nat.mod_modEq z.2 M).symm
      exact congrArg₂ (· * ·) hf hg
    _ = ∑ w ∈ (alnBox (p*M)).image splitResidues, f w.1 * g w.2 := by
      rw [Finset.sum_image inject]
    _ = (∑ z ∈ alnBox p, f z) * (∑ z ∈ alnBox M, g z) := by
      rw [image, Finset.sum_product, Finset.sum_mul_sum]

-- The induction follows zephyr_product from ZephyrProduct.
theorem aln_product (S : Finset ℕ) (f : ℕ → ℕ × ℕ → ℚ)
    (prime : ∀ p ∈ S, Nat.Prime p) (per : ∀ p ∈ S, AlnPeriodic p (f p)) :
    ∑ z ∈ alnBox (∏ p ∈ S, p), ∏ p ∈ S, f p z = ∏ p ∈ S, ∑ z ∈ alnBox p, f p z := by
  induction S using Finset.induction_on with
  | empty => simp [alnBox, Finset.sum_product]
  | @insert p S hp ih =>
    have ps : ∀ q ∈ S, Nat.Prime q := fun q hq => prime q (mem_insert_of_mem hq)
    have fs : ∀ q ∈ S, AlnPeriodic q (f q) := fun q hq => per q (mem_insert_of_mem hq)
    have pp := prime p (mem_insert_self _ _)
    have mp : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq ↦ (ps q hq).pos
    have cop : Nat.Coprime p (∏ q ∈ S, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes pp (ps q hq)).mpr (fun h => hp (h.symm ▸ hq))
    simp only [Finset.prod_insert hp]
    rw [aln_combine pp.pos mp cop (per p (mem_insert_self _ _)) (aln_period_prod fs), ih ps fs]

#print axioms aln_period_prod
#print axioms aln_combine
#print axioms aln_product

end FiveSeedForest
