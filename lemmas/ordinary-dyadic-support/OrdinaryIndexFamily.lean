import OrdinaryCoreCharge
import OrdinaryDisjointSource
import Mathlib.FieldTheory.Finite.Basic
namespace OrdinaryDyadicSupport
open Finset
open OrdinaryDyadicReference.Fixed257CanonicalFibre (descendants)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- A root remembers its prime index through the multiplicative order of -256. -/
theorem root_index {l p : ℕ} (pl : l.Prime) (lo : Odd l) (away : l≠257)
    (pp : p.Prime) (dv : p∣primeFactor l) : orderOf (-(256:ZMod p))=l := by
  let : Fact l.Prime := ⟨pl⟩
  have ⟨eq,_,_,az⟩ := prime_factor_arithmetic pl lo (dvd_refl l) away
  have f : p∣256^l+1 := dv.trans (by rw [←show (2:ℕ)^8=256 by decide,←pow_mul,←eq];exact dvd_mul_left ..)
  have zz := (ZMod.natCast_eq_zero_iff _ _).mpr f
  push_cast at zz
  apply orderOf_eq_prime
  · rw [lo.neg_pow];linear_combination -zz
  · intro neg
    have z : ((257:ℕ):ZMod p)=0 := by push_cast;linear_combination -neg
    have p257 := (Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 257)).mp ((ZMod.natCast_eq_zero_iff _ _).mp z)
    exact az (p257 ▸ dv)

theorem distinct_fibres {n l q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (ha : padicValNat 2 n %16=8)
    (pl : l.Prime) (dl : l∣padicValNat 2 n/8) (zl : l≠257)
    (pq : q.Prime) (dq : q∣padicValNat 2 n/8) (zq : q≠257) (ne : l≠q) :
    Disjoint (descendants (ordinary n 257) (primeFactor l)) (descendants (ordinary n 257) (primeFactor q)) := by
  have odd : Odd (padicValNat 2 n/8) := ⟨padicValNat 2 n/16,by omega⟩
  have cl := prime_factor_arithmetic pl odd dl zl
  have cq := prime_factor_arithmetic pq odd dq zq
  have cop : Nat.Coprime (primeFactor l) (primeFactor q) := by
    apply Nat.coprime_of_dvd
    intro p pp pL pQ
    exact ne ((root_index pl (Odd.of_dvd_nat odd dl) zl pp pL).symm.trans
      (root_index pq (Odd.of_dvd_nat odd dq) zq pp pQ))
  obtain ⟨zn,simple⟩ := simple_of_unique_repeated hn.2.ne' sole
  obtain ⟨_,bal⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 257),zn,hn.2.ne'⟩)
    (by decide) simple
  have sets : (n.primeFactors.erase 2).filter (fun p => p∉({257}:Finset ℕ))=ordinary n 257 := by
    ext p;simp only [ordinary,mem_filter,mem_erase,mem_singleton];tauto
  rw [sets,Nat.factorization_def n Nat.prime_two,←show 8*(padicValNat 2 n/8)=padicValNat 2 n by omega] at bal
  exact OrdinaryDyadicReference.Fixed257CanonicalFibre.disjoint
    (fun p pm => ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp pm).1,(mem_filter.mp pm).2⟩)
    bal cl.2.1 cq.2.1 cop

/-- At most three disjoint prime-index fibres avoid the charge floor. All of
the others draw from the single 257-valuation of the original number. -/
theorem family_charge_floor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (ha : padicValNat 2 n %16=8)
    (support : core607⊆ordinary n 257 ∨ core1783⊆ordinary n 257)
    (I : Finset ℕ) (indices : ∀l∈I,l.Prime ∧ l∣padicValNat 2 n/8 ∧ l≠257) :
    888*(I.card-3) ≤ n.factorization 257 := by
  classical
  let T (l : ℕ) := descendants (ordinary n 257) (primeFactor l)
  let A := I.filter (fun l => (anchors∩T l).Nonempty)
  let B := I \ A
  have dj : (I : Set ℕ).PairwiseDisjoint T := by
    intro l lm q qm ne
    obtain ⟨pl,dl,zl⟩ := indices l lm
    obtain ⟨pq,dq,zq⟩ := indices q qm
    exact distinct_fibres hn sole ha pl dl zl pq dq zq ne
  let f (l : ℕ) := if h:l∈A then (mem_filter.mp h).2.choose else 0
  have spec (l : ℕ) (lm : l∈A) : f l∈anchors ∩ T l := by
    change (if h:l∈A then (mem_filter.mp h).2.choose else 0)∈_
    rw [dif_pos lm];exact (mem_filter.mp lm).2.choose_spec
  have ac : A.card≤3 := by
    have cmp : A.card≤anchors.card := by
      apply card_le_card_of_injOn f (fun l lm => (mem_inter.mp (spec l lm)).1)
      intro l lm q qm eq
      by_contra ne
      have dis := dj (mem_filter.mp lm).1 (mem_filter.mp qm).1 ne
      exact disjoint_left.mp dis (mem_inter.mp (spec l lm)).2 (eq ▸ (mem_inter.mp (spec q qm)).2)
    exact cmp.trans (by decide : anchors.card≤3)
  have bI : B⊆I := sdiff_subset
  have high (l : ℕ) (lm : l∈B) : 888≤localCharge (T l) := by
    obtain ⟨pl,dl,zl⟩ := indices l (bI lm)
    have z := three_anchors_or_charge hn sole ha pl dl zl support
    exact z.resolve_left (fun h => (mem_sdiff.mp lm).2 (mem_filter.mpr ⟨bI lm,h⟩))
  have cnt : I.card-3≤B.card := by
    change _ ≤ (I \ A).card
    rw [card_sdiff_of_subset (filter_subset _ _)]
    change I.card-3≤I.card-A.card
    omega
  calc _ ≤ 888*B.card := Nat.mul_le_mul_left _ cnt
       _ = ∑_l∈B,(888:ℕ) := by simp [Nat.mul_comm]
       _ ≤ ∑l∈B,localCharge (T l) := sum_le_sum high
       _ = ∑p∈B.biUnion T,(p+1).factorization 257 := by
         symm
         exact sum_biUnion (fun l lm q qm ne => dj (bI lm) (bI qm) ne)
       _ ≤ _ := valuation_capacity hn sole (by norm_num : Nat.Prime 257) (by decide) (by
         intro p pm;obtain ⟨l,_,pl⟩ := mem_biUnion.mp pm;exact (mem_filter.mp pl).1)

#print axioms family_charge_floor
end OrdinaryDyadicSupport
