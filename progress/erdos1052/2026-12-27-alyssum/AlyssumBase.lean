import AlnusComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {B D Z b p : ℕ} {A : Finset ℕ}

def alyH (D : ℕ) : ℚ := ∑ n∈Icc 1 D,(1:ℚ)/n

def alyFree (D Z : ℕ) : Finset ℕ := (Icc 1 D).filter fun n => n.Coprime Z

noncomputable def alyGood (D Z : ℕ) : Finset ℕ := (alyFree D Z).filter Squarefree

noncomputable def alyFamily (D Z : ℕ) : Finset (Finset ℕ) :=
  (alyGood D Z).image Nat.primeFactors

noncomputable def alyEuler (Z : ℕ) : ℚ := ∏ p∈Z.primeFactors,(1-(1:ℚ)/p)

theorem aly_free_mem (hb : b∈alyFree D Z) : 0<b ∧ b≤D ∧ b.Coprime Z := by
  obtain ⟨range,co⟩ := mem_filter.mp hb
  exact ⟨(mem_Icc.mp range).1,(mem_Icc.mp range).2,co⟩

theorem aly_coprime (hb : b∈alyFree D Z) (hp : p∈b.primeFactors) :
    p.Prime ∧ ¬p∣Z := by
  have pp := Nat.prime_of_mem_primeFactors hp
  exact ⟨pp,fun dv => pp.ne_one (Nat.eq_one_of_dvd_coprimes (aly_free_mem hb).2.2
    (Nat.dvd_of_mem_primeFactors hp) dv)⟩

theorem aly_product (ha : A∈alyFamily D Z) : (∏ p∈A,p)≤D := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  obtain ⟨free,sq⟩ := mem_filter.mp hb
  rw [Nat.prod_primeFactors_of_squarefree sq]
  exact (aly_free_mem free).2.1

theorem aly_prime (ha : A∈alyFamily D Z) (hp : p∈A) : p.Prime ∧ ¬p∣Z := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  exact aly_coprime (mem_filter.mp hb).1 hp

theorem aly_card (D Z : ℕ) : (alyFamily D Z).card≤D := by
  have sub : alyGood D Z⊆Icc 1 D :=
    fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have le := card_le_card sub
  rw [Nat.card_Icc,Nat.add_sub_cancel] at le
  exact card_image_le.trans le

theorem aly_empty (dp : 0<D) (Z : ℕ) : ∅∈alyFamily D Z := by
  have one : 1∈alyFree D Z := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,dp⟩,Nat.coprime_one_left _⟩
  exact mem_image.mpr ⟨1,mem_filter.mpr ⟨one,squarefree_one⟩,by simp⟩

theorem aly_equal (D Z : ℕ) :
    ∑ A∈alyFamily D Z,alnMass A = ∑ b∈alyGood D Z,alnMass b.primeFactors := by
  unfold alyFamily
  apply sum_image
  intro a ha b hb eq
  have sa : Squarefree a := (mem_filter.mp ha).2
  have sb : Squarefree b := (mem_filter.mp hb).2
  rw [←Nat.prod_primeFactors_of_squarefree sa,←Nat.prod_primeFactors_of_squarefree sb,eq]

#print axioms aly_free_mem
#print axioms aly_coprime
#print axioms aly_product
#print axioms aly_prime
#print axioms aly_card
#print axioms aly_empty
#print axioms aly_equal

end FiveSeedForest
