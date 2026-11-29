import OrdinaryChargeTables
namespace OrdinaryDyadicSupport
open Finset
open OrdinaryDyadicReference.Fixed257CanonicalFibre (descendants)

def weightSum (cost : ℕ → ℕ) (S : Finset ℕ) := ∑p∈S,cost p

def chargeAllowance (C : Finset ℕ) (allowed : Finset (ℕ×ℕ)) (cost : ℕ → ℕ) : Prop :=
    ∀S∈blockOptions C, ∀entry∈allowed, entry.2=keyOf S → 888≤entry.1+weightSum cost S

instance (C : Finset ℕ) (allowed : Finset (ℕ×ℕ)) (cost : ℕ → ℕ) :
    Decidable (chargeAllowance C allowed cost) := by unfold chargeAllowance;infer_instance

def cost607 : ℕ → ℕ
  | 3 => 577
  | 7 => 498
  | 31 => 703
  | _ => 0

def cost1783 : ℕ → ℕ
  | 3 => 44
  | 7 => 320
  | 31 => 525
  | _ => 0

def cost3967 : ℕ → ℕ
  | 7 => 498
  | _ => 0

theorem cost_checks : chargeAllowance core607 allowed607 cost607 ∧
    chargeAllowance core1783 allowed1783 cost1783 ∧ chargeAllowance core3967 allowed3967 cost3967 := by
  decide +kernel

/-- Charges add across disjoint fibres. Each compensating core prime can be
spent by only one member of the family. -/
theorem weighted_families {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (ha : padicValNat 2 n %16=8)
    {C : Finset ℕ} (cs : C⊆ordinary n 257) {table : WindowTable} {allowed : Finset (ℕ×ℕ)}
    (cert : certified C table allowed) {cost : ℕ → ℕ} (paid : chargeAllowance C allowed cost)
    (I : Finset ℕ) (indices : ∀l∈I,l.Prime ∧ l∣padicValNat 2 n/8 ∧ l≠257) :
    888*I.card ≤ n.factorization 257+weightSum cost C := by
  classical
  let T (l : ℕ) := descendants (ordinary n 257) (primeFactor l)
  let S (l : ℕ) := C∩T l
  have dj : (I : Set ℕ).PairwiseDisjoint T := by
    intro l lm q qm ne
    obtain ⟨pl,dl,zl⟩ := indices l lm
    obtain ⟨pq,dq,zq⟩ := indices q qm
    exact distinct_fibres hn sole ha pl dl zl pq dq zq ne
  have ds : (I : Set ℕ).PairwiseDisjoint S := fun l lm q qm ne =>
    (dj lm qm ne).mono (inter_subset_right ..) (inter_subset_right ..)
  have step (l : ℕ) (lm : l∈I) : 888≤localCharge (T l)+weightSum cost (S l) := by
    obtain ⟨pl,dl,zl⟩ := indices l lm
    rcases actual_charge_table hn sole ha pl dl zl cs cert with big|hit
    · change 888≤localCharge (T l) at big;omega
    · exact paid (S l) (actual_block_option hn sole ha pl dl zl cs) _ hit rfl
  have charges : ∑l∈I,localCharge (T l)≤n.factorization 257 := by
    change ∑l∈I,∑p∈T l,(p+1).factorization 257≤_
    rw [←sum_biUnion dj]
    apply valuation_capacity hn sole (by norm_num : Nat.Prime 257) (by decide)
    intro p pm;obtain ⟨l,_,pl⟩ := mem_biUnion.mp pm;exact (mem_filter.mp pl).1
  have extra : ∑l∈I,weightSum cost (S l)≤weightSum cost C := by
    unfold weightSum
    rw [←sum_biUnion ds]
    exact sum_le_sum_of_subset_of_nonneg (fun p pm => by
      obtain ⟨l,_,inS⟩ := mem_biUnion.mp pm;exact (mem_inter.mp inS).1) (fun _ _ _ => Nat.zero_le _)
  have bound := sum_le_sum step
  rw [sum_add_distrib] at bound
  rw [Nat.mul_comm 888 I.card]
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using bound.trans (add_le_add charges extra)

theorem budget607 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (ha : padicValNat 2 n %16=8)
    (cs : core607⊆ordinary n 257) (I : Finset ℕ) (idx : ∀l∈I,l.Prime ∧ l∣padicValNat 2 n/8 ∧ l≠257) :
    888*I.card ≤ n.factorization 257+1778 := by
  simpa only [show weightSum cost607 core607=1778 by decide] using weighted_families hn sole ha cs checked607 cost_checks.1 I idx

theorem budget1783 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (ha : padicValNat 2 n %16=8)
    (cs : core1783⊆ordinary n 257) (I : Finset ℕ) (idx : ∀l∈I,l.Prime ∧ l∣padicValNat 2 n/8 ∧ l≠257) :
    888*I.card ≤ n.factorization 257+889 := by
  simpa only [show weightSum cost1783 core1783=889 by decide] using weighted_families hn sole ha cs checked1783 cost_checks.2.1 I idx

theorem budget3967 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (ha : padicValNat 2 n %16=8)
    (cs : core3967⊆ordinary n 257) (I : Finset ℕ) (idx : ∀l∈I,l.Prime ∧ l∣padicValNat 2 n/8 ∧ l≠257) :
    888*I.card ≤ n.factorization 257+498 := by
  simpa only [show weightSum cost3967 core3967=498 by decide] using weighted_families hn sole ha cs checked3967 cost_checks.2.2 I idx

#print axioms budget607
#print axioms budget1783
#print axioms budget3967
end OrdinaryDyadicSupport
