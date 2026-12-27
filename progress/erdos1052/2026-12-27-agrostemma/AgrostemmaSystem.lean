import AgeratumConsecutive

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

-- The period estimate is adapted from agr_product with fourth powers.
theorem ags_product {t x s : ℕ} (xx : x = 2^(2*t)) (size : t*s ≤ x) :
    primorial x * (x^4)^s ≤ 2^(10*x) := by
  have eq : (x^4)^s = 2^(8*(t*s)) := by
    rw [xx, ← pow_mul, ← pow_mul]
    congr 1
    ring
  calc
    _ ≤ 4^x * (x^4)^s := Nat.mul_le_mul_right _ (primorial_le_four_pow x)
    _ = 2^(2*x+8*(t*s)) := by rw [eq, pow_add, pow_mul (2:ℕ) 2 x]; norm_num
    _ ≤ 2^(10*x) := Nat.pow_le_pow_right (by decide) (by omega)

-- The fresh-prime assignment follows the embedding in agr_crt.
theorem ags_system {C R w t x : ℕ} {S T : Finset ℕ}
    (xx : x = 2^(2*t)) (tp : 0 < t) (rx : R ≤ x) (wp : 0 < w) (wr : 4*w ≤ R)
    (room : 4*C*x+1 ≤ x^2) (sub : S ⊆ Icc w (C*x)) (small : S.card ≤ x/t)
    (ct : S.card ≤ T.card) (fresh : ∀ p ∈ T, p.Prime ∧ x^2 < p ∧ p ≤ x^4) :
    ∃ (F : Finset ℕ) (b : ℕ → ℕ), (∏ p ∈ F, p) ≤ 2^(10*x) ∧
      (∀ p ∈ F, p.Prime ∧ 0 < b p ∧ b p < p) ∧
      (∀ p : ℕ, p.Prime → p ≤ x → p ∈ F ∧ b p = if p ≤ R then 1 else p+1-4*w) ∧
      (∀ n ∈ S, ∃ q ∈ F, x^2 < q ∧ q ≤ x^4 ∧ b q = 1+4*(n-w)) := by
  classical
  have xsq : x ≤ x^2 := le_self_pow₀ (by omega : 1 ≤ x) (by decide : (2 : ℕ) ≠ 0)
  have size : Fintype.card S ≤ Fintype.card T := by simpa only [Fintype.card_coe] using ct
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  let q : S ↪ ℕ := e.trans (Function.Embedding.subtype (· ∈ T))
  have hq (n : S) : (q n).Prime ∧ x^2 < q n ∧ q n ≤ x^4 := fresh (q n) (e n).property
  let V : Finset ℕ := Finset.univ.map q
  have hV (p : ℕ) (hp : p ∈ V) : p.Prime ∧ x^2 < p ∧ p ≤ x^4 := by
    obtain ⟨n, _, rfl⟩ := Finset.mem_map.mp hp
    exact hq n
  have hcard : V.card = S.card := by
    change ((Finset.univ : Finset S).map q).card = S.card
    rw [Finset.card_map, Finset.card_univ, Fintype.card_coe]
  have hdisj : Disjoint x.primesLE V := by
    rw [Finset.disjoint_left]
    intro p hp hv
    exact (not_lt_of_ge ((Nat.le_of_mem_primesLE hp).trans xsq)) (hV p hv).2.1
  let b (p : ℕ) : ℕ :=
    if h : ∃ n : S, q n = p then 1+4*(((Classical.choose h : S) : ℕ)-w)
    else if p ≤ R then 1 else p+1-4*w
  have smallRes (p : ℕ) (hp : p ≤ x) : b p = if p ≤ R then 1 else p+1-4*w := by
    have hnot : ¬ ∃ n : S, q n = p := by
      rintro ⟨n, hn⟩
      exact (not_lt_of_ge (hp.trans xsq)) (hn ▸ (hq n).2.1)
    simp only [b, dif_neg hnot]
  have assigned (n : S) : b (q n) = 1+4*((n : ℕ)-w) := by
    have h : ∃ j : S, q j = q n := ⟨n, rfl⟩
    have he : Classical.choose h = n := q.injective (Classical.choose_spec h)
    simp only [b, dif_pos h, he]
  have prodBound : (∏ p ∈ x.primesLE ∪ V, p) ≤ primorial x * (x^4)^S.card := by
    rw [Finset.prod_union hdisj, ← primorial_eq_prod_primesLE, ← hcard, ← Finset.prod_const]
    exact Nat.mul_le_mul_left _ (Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _) fun p hp ↦ (hV p hp).2.2)
  have cardBound : t*S.card ≤ x := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le tp).mp small
  refine ⟨x.primesLE ∪ V, b, prodBound.trans (ags_product xx cardBound), ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hsmall | hlarge
    · obtain ⟨px, pp⟩ := Nat.mem_primesLE.mp hsmall
      refine ⟨pp, ?_⟩
      rw [smallRes p px]
      by_cases le : p ≤ R
      · rw [if_pos le]
        exact ⟨by decide, pp.one_lt⟩
      · rw [if_neg le]
        omega
    · obtain ⟨n, _, rfl⟩ := Finset.mem_map.mp hlarge
      obtain ⟨pp, above, _⟩ := hq n
      have hn : (n : ℕ) ≤ C*x := (Finset.mem_Icc.mp (sub n.property)).2
      have hr : 4*(C*x)+1 ≤ x^2 := by simpa only [Nat.mul_assoc] using room
      refine ⟨pp, ?_⟩
      rw [assigned n]
      omega
  · intro p pp hp
    exact ⟨Finset.mem_union_left _ (Nat.mem_primesLE.mpr ⟨hp, pp⟩), smallRes p hp⟩
  · intro n hn
    let j : S := ⟨n, hn⟩
    have pV : q j ∈ V := Finset.mem_map_of_mem q (Finset.mem_univ j)
    exact ⟨q j, Finset.mem_union_right _ pV, (hq j).2.1, (hq j).2.2, assigned j⟩

#print axioms ags_product
#print axioms ags_system

end FiveSeedForest
