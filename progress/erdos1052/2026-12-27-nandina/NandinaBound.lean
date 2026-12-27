import NandinaSum
import NandinaFailure

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

theorem ndn_absolute_failure {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (le : padicValNat 2 n-2*bayWidth d≤U) : padicValNat 2 n∈ndnAbsolute U := by
  unfold ndnAbsolute
  by_cases big : 2^((U+4)/4)≤padicValNat 2 n
  · obtain ⟨i,lt,hit⟩ := ndn_small_failure D free ep bad le big
    exact mem_union_left _ (ndn_prefix_mem (i:=i) (U:=U) lt hit)
  exact mem_union_right _ (mem_range.mpr (by omega))

theorem ndn_absolute_uniform (U : ℕ) (lo : 8≤U) :
    ∃ F : Finset ℕ, (∀ e∈F, Nat.Prime e) ∧ F.card≤3200001*2^((5*U+17)/18) ∧
      ∀ (n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
        (padicValNat 2 n).Prime → padicValNat 2 n-2*bayWidth d≤U →
        padicValNat 2 n∉F → 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  refine ⟨(ndnAbsolute U).filter Nat.Prime,fun _ h => (mem_filter.mp h).2,
    (card_filter_le _ _).trans (ndn_absolute_card lo),?_⟩
  intro n S d D free ep le clear
  by_contra! bad
  exact clear (mem_filter.mpr ⟨ndn_absolute_failure D free ep bad le,ep⟩)

noncomputable def ndnExceptions (R U k : ℕ) : Finset ℕ :=
  ((ndnAbsolute U).image (fun e => e%2^R) ∪ ndnLarge R k) ∩ range (2^R)

theorem ndn_subset (R U k : ℕ) : ndnExceptions R U k ⊆ range (2^R) :=
  inter_subset_right

theorem ndn_count (lo : 8≤U) (kr : k+1≤R) :
    (ndnExceptions R U k).card≤2^(22+max ((5*U+17)/18) ((5*R+17)/18+k)) := by
  let t := max ((5*U+17)/18) ((5*R+17)/18+k)
  have x : (ndnAbsolute U).card ≤ 3200001*2^t :=
    (ndn_absolute_card lo).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide) (le_max_left _ _)))
  have y : (ndnLarge R k).card ≤ 776057*2^t :=
    (ndn_large_card kr).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide) (le_max_right _ _)))
  unfold ndnExceptions
  apply (card_le_card inter_subset_left).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_image_le.trans x) y).trans
  rw [←add_mul,pow_add]
  exact Nat.mul_le_mul_right _ (by decide)

theorem ndn_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) (rpos : 1≤R) (wide : 2*R≤U)
    (le : padicValNat 2 n-2*bayWidth d≤max U (Nat.log 2 (padicValNat 2 n)+k))
    (clear : padicValNat 2 n%2^R∉ndnExceptions R U k) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  apply clear
  apply mem_inter.mpr
  refine ⟨?_,mem_range.mpr (Nat.mod_lt _ (by positivity))⟩
  by_cases small : padicValNat 2 n-2*bayWidth d≤U
  · exact mem_union_left _ (mem_image_of_mem _ (ndn_absolute_failure D free ep bad small))
  exact mem_union_right _ (ndn_large_failure (K:=k) D free ep bad rpos (by omega) (by omega))

#print axioms ndn_absolute_failure
#print axioms ndn_absolute_uniform
#print axioms ndn_subset
#print axioms ndn_count
#print axioms ndn_height

end FiveSeedForest
