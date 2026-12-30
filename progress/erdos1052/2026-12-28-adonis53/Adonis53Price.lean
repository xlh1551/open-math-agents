import Adonis53Support

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

/-- Test whether the prefix x/y and an additional lower bound a/b
already exceed the permitted ratio. -/
def adoLimit (x y a b : ℕ) : Bool :=
  (y*b*(nmxNum false tmxH50.1*(2^500+1))).blt
    (x*a*(nmxDen false tmxH50.1*2^500))

def adoCrude (x y h : ℕ) : Bool :=
  adoLimit x y (58000^(h-21)*(2^24)^21) (58001^(h-21)*(2^24+1)^21)

def adoOver (x y t : ℕ) : Bool :=
  adoLimit x y (t*(2^24*(2^27)^20)) ((t+1)*((2^24+1)*(2^27+1)^20))

def adoStrict (x y p : ℕ) : Bool :=
  (y*(p+1)*nmxNum false tmxH50.1).blt (x*p*nmxDen false tmxH50.1)

variable {n x y a b p : ℕ} {S : Finset ℕ} {z : ℚ}

theorem ado_limit (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (price : gerRep x y (arnRatio (adoPrefix n S)))
    (ratio : gerRep a b z) (floor : z ≤ arnRatio (adoRest n S)) :
    adoLimit x y a b = false := by
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  have sub : adoPrefix n S ⊆ kdnOutside n S false := filter_subset _ _
  have upper := (kdn_interval D large ha hb sub).2
  rw [tgn_target D large cost at60] at upper
  have nn : 0 ≤ arnRatio (adoPrefix n S) := prod_nonneg fun _ _ => by positivity
  exact ger_cmp (ger_mul price ratio) (ger_mul (nmx_target false tmxH50.1) nmx_delta)
    ((mul_le_mul_of_nonneg_left floor nn).trans upper)

theorem ado_crude (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (num : (adoRoots n S).card = 21) (price : gerRep x y (arnRatio (adoPrefix n S))) :
    adoCrude x y (adoRest n S).card = false := by
  have many : 20 < ((adoRest n S).filter fun q => 2^24 ≤ q).card := by
    apply (show 20 < (adoRoots n S).card by omega).trans_le
    apply card_le_card
    intro q qm
    obtain ⟨m, far⟩ := ado_root_mem D large cost at60 qm
    exact mem_filter.mpr ⟨m, far.le⟩
  have lo : ∀ q ∈ adoRest n S, 58000 ≤ q := nrx_lower _ _
  have bound := (kdn_floor le_rfl lo many).2
  exact ado_limit D large cost at60 price
    (ger_mul (ger_pow (nmx_part 58000) ((adoRest n S).card-21))
      (ger_pow (nmx_part (2^24)) 21)) bound

/-- Price the extra ordinary nonroot exactly in the strict lower test.
For the upper test, charge one root at the old threshold and the other
twenty at the new threshold. The same upper test works at every t ≤ p. -/
theorem ado_prices (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (num : (adoRoots n S).card = 21) (price : gerRep x y (arnRatio (adoPrefix n S)))
    (rest : adoRest n S = insert p (adoRoots n S)) (out : p ∉ adoRoots n S) :
    adoStrict x y p = true ∧ ∀ t ≤ p, adoOver x y t = false := by
  have pm : p ∈ adoRest n S := by rw [rest]; exact mem_insert_self _ _
  obtain ⟨m, miss⟩ := mem_sdiff.mp pm
  constructor
  · have shape := (scl_equality D large cost).1
    have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
    have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
    have sub : insert p (adoPrefix n S) ⊆ kdnOutside n S false :=
      insert_subset m (filter_subset _ _)
    have strict := (kdn_interval D large ha hb sub).1
    rw [tgn_target D large cost at60, arnRatio, prod_insert miss, mul_comm] at strict
    exact nmx_strict (nmx_target false tmxH50.1) (nmx_update price p) strict
  intro t tp
  have mono : nrxPart t ≤ nrxPart p := by
    unfold nrxPart
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have le : (t:ℚ) ≤ p := by exact_mod_cast tp
    linarith only [le]
  have lo : ∀ q ∈ adoRoots n S, 2^24 ≤ q := fun _ qm =>
    (ado_root_mem D large cost at60 qm).2.le
  have floor : nrxPart (2^24) * nrxPart (2^27)^20 ≤ arnRatio (adoRoots n S) := by
    have low := (kdn_floor num.le lo (ado_far D large cost at60 num rest)).2
    change nrxPart (2^24)^1 * nrxPart (2^27)^20 ≤ _ at low
    rwa [pow_one] at low
  have bound : nrxPart t * (nrxPart (2^24) * nrxPart (2^27)^20) ≤
      arnRatio (adoRest n S) := by
    rw [rest, arnRatio, prod_insert out]
    exact mul_le_mul mono floor (mul_nonneg (ner_part _) (pow_nonneg (ner_part _) _)) (ner_part _)
  exact ado_limit D large cost at60 price
    (ger_mul (nmx_part t) (ger_mul (nmx_part (2^24)) (ger_pow (nmx_part (2^27)) 20))) bound

#print axioms ado_limit
#print axioms ado_crude
#print axioms ado_prices

end FiveSeedForest
