import CarnelianWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n s q m v A B d : ℕ} {S : Finset ℕ}

-- Carlina's gap estimate with ten guaranteed large powers.
theorem cne_gap (O : Finset ℕ) (x : ℕ → ℕ) (xp : ∀ p ∈ O, 0 < x p)
    (bp : 0 < B) (eq : A * (∏ p ∈ O, (x p + 1)) = B * ∏ p ∈ O, x p)
    (count : O.card ≤ d) (cap : d ≤ 19)
    (big : 10 ≤ (O.filter fun p => 2^50 ≤ x p).card) :
    A < B ∧ ((B-A)*(2^50+1) ≤ 19*B ∨
      ∃ q ∈ O, (∀ p ∈ O, x q ≤ x p) ∧ x q < 2^50 ∧ A*(x q+1) ≤ B*x q ∧
        ((B-A)*(2^50+1)-19*B)*(x q+1) ≤ (d-10)*B*(2^50+1)) := by
  let L := O.filter fun p => x p < 2^50
  have sub : L ⊆ O := filter_subset _ _
  have same : O \ L = O.filter fun p => 2^50 ≤ x p := by
    ext p
    simp only [L, mem_sdiff, mem_filter, not_and, not_lt]
    tauto
  have many : 10 ≤ (O \ L).card := by rw [same]; exact big
  have split := card_sdiff_add_card_eq_card sub
  obtain ⟨q, mem, low⟩ := O.exists_min_image x (card_pos.mp (by omega))
  obtain ⟨ab, first, last⟩ := crd_min O x bp mem low eq
  refine ⟨ab, ?_⟩
  by_cases tall : 2^50 ≤ x q
  · exact Or.inl ((Nat.mul_le_mul_left (B-A) (Nat.succ_le_succ tall)).trans
      (last.trans (Nat.mul_le_mul_right _ (count.trans cap))))
  refine Or.inr ⟨q, mem, low, lt_of_not_ge tall, first, ?_⟩
  have high : ∀ p ∈ O \ L, 2^50 ≤ x p := by
    rw [same]
    exact fun _ h => (mem_filter.mp h).2
  obtain ⟨lt, bound⟩ := crs_tail O L x sub xp bp eq (card_pos.mp (by omega)) high
  have tail := bound.trans (Nat.mul_le_mul_right _ (show (O \ L).card ≤ 19 by omega))
  have loss := crd_loss L x (u:=x q) (fun _ m => low _ (sub m))
  have le : (∏ p ∈ L, x p) ≤ ∏ p ∈ L, (x p+1) :=
    prod_le_prod' (fun _ _ => Nat.le_succ _)
  have pos : 0 < ∏ p ∈ L, (x p+1) := prod_pos (fun _ _ => Nat.succ_pos _)
  exact (crl_estimate pos le ab lt tail loss).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

-- Every small continuation is an ordinary prime. The near case is left open.
theorem cne_prefix {J : Finset ℕ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 3)
    (high : ∀ s ∈ S.erase 11, 256 ∣ n.factorization s)
    (sub : J ⊆ crdOutside n S) (small : ∀ p ∈ J, crdPower n p < 2^50)
    (pay : 2^v ∣ ∏ p ∈ J, (crdPower n p+1)) :
    let T := sourceForest n S 2
    let W := crdOutside n S \ J
    let m := padicValNat 2 n+1-charge T 2
    let a := aubOdd S T * ∏ p ∈ J, (crdPower n p+1)
    let b := 2^m * ∏ p ∈ J, crdPower n p
    v+10 ≤ m ∧ a < b ∧
      ((b-a)*(2^50+1) ≤ 19*b ∨
        ∃ q ∈ W, (∀ p ∈ W, crdPower n q ≤ crdPower n p) ∧
          crdPower n q < 2^50 ∧ a*(crdPower n q+1) ≤ b*crdPower n q ∧
          ((b-a)*(2^50+1)-19*b)*(crdPower n q+1) ≤ (m-v-10)*b*(2^50+1) ∧
          crdPower n q+1 ∣ 2^m * ((∏ s ∈ S, crdPower n s) * ∏ p ∈ J \ S, p) ∧
          q ∉ S ∧ crdPower n q = q ∧ q.Prime ∧ q%6 = 1) := by
  intro T W m a b
  have count : v+W.card ≤ m := crl_budget D sub pay
  have cap : m ≤ 19 := crs_three D cost
  have many : 10 ≤ (W.filter fun p => 2^50 ≤ crdPower n p).card := by
    refine (cne_many D large cost high).trans (card_le_card ?_)
    intro p pm
    obtain ⟨po, ge⟩ := mem_filter.mp pm
    have out : p ∉ J := fun pj => ge.not_gt (small p pj)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨po, out⟩, ge⟩
  have room : 10 ≤ W.card := many.trans (card_le_card (filter_subset _ _))
  obtain ⟨pos, eq⟩ := crl_prefix D sub
  obtain ⟨lt, near|more⟩ := cne_gap W (crdPower n)
    (fun p h => crd_pos n (mem_sdiff.mp h).1) pos eq
    (show W.card ≤ m-v by omega) (by omega) many
  · exact ⟨by omega, lt, Or.inl near⟩
  obtain ⟨q, mem, low, below, left, right⟩ := more
  exact ⟨by omega, lt, Or.inr ⟨q, mem, low, below, left, right,
    crl_support D sub mem low, cne_plain D large cost high (mem_sdiff.mp mem).1 below⟩⟩

#print axioms cne_gap
#print axioms cne_prefix

end FiveSeedForest
