import FiveBinarySimultaneous
namespace FivePrimeComplements
open FiveNoFive FiveBothOrders FiveTightOrders FermatSquarefree Finset
set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

private def smallAt (p : ℕ) : ℕ := (survivors.lookup p).getD 0
private theorem row_table : ∀p∈sevenExceptions,(p,smallAt p)∈survivors := by decide +kernel
private theorem low_table : ∀p∈sevenExceptions,(p,smallAt p)∈kept53Low → p=59494867 := by decide +kernel
private theorem table41 : ∀p∈sevenExceptions,(p,smallAt p)∈kept41 →
    p∈([2550853,103443787,166626487]:List ℕ) := by decide +kernel

theorem sole_low_candidate {n p : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (low : n.factorization 11=2) (hm : p∈exceptional (padicValNat 2 n)) : p=59494867 := by
  obtain ⟨mem,hi,comp,few⟩:=mem_filter.mp hm
  obtain ⟨pp,pa,_⟩:=Nat.mem_primeFactors.mp mem
  have ex:=seven_of_one_large D big h13 pp pa hi comp few
  have shape:=(second_supplier_is_373 D big h13 low).1
  exact low_table p ex (refine53Low D shape big h13 low (row_table p ex) pa)

theorem three_candidates_on_41 {n p : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (shape : S={11,17,19,41,79}) (hm : p∈exceptional (padicValNat 2 n)) :
    p∈([2550853,103443787,166626487]:List ℕ) := by
  obtain ⟨mem,hi,comp,few⟩:=mem_filter.mp hm
  obtain ⟨pp,pa,_⟩:=Nat.mem_primeFactors.mp mem
  have ex:=seven_of_one_large D big h13 pp pa hi comp few
  exact table41 p ex (refine41 D shape big h13 (row_table p ex) pa)

theorem every_composite_has_pair_of_low_seven {n p : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (low : n.factorization 11=2) (s : 7∣padicValNat 2 n)
    (pp : p.Prime) (hi : 7<p) (pa : p∣padicValNat 2 n) (comp : ¬(block p).Prime) :
    2≤(large (block p).primeFactors billionThreshold).card := by
  by_contra! few
  have hm : p∈exceptional (padicValNat 2 n) := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨pp,pa,by omega⟩,hi,comp,by omega⟩
  obtain rfl:=sole_low_candidate D big h13 low hm
  have cop : Nat.Coprime 7 59494867 := by decide
  have blocked:=FiveBinaryIndexProducts.excluded_index D (d:=416464069) (by decide)
  exact blocked (cop.mul_dvd_of_dvd_of_dvd s pa)
end FivePrimeComplements
#print axioms FivePrimeComplements.sole_low_candidate
#print axioms FivePrimeComplements.three_candidates_on_41
#print axioms FivePrimeComplements.every_composite_has_pair_of_low_seven
