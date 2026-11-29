import FiveBothCubicRule
namespace FiveBothOrders
open FiveNoFive Finset

theorem small_cubic_of_rows {n b : ℕ} {S : Finset ℕ} (D : Data n S)
    (ba : b∣padicValNat 2 n) (rows : HasRows b) :
    (∏q∈(2^b+1).primeFactors.filter (·≤1000000000),q)^2≤54*b^3 := by
  classical
  let T := (2^b+1).primeFactors.filter (·≤1000000000)
  have base := cubic_of_rows D ba rows
  change (∏q∈T.erase 3,q)^2≤6*b^3 at base
  change (∏q∈T,q)^2≤54*b^3
  by_cases three : 3∈T
  · rw [←insert_erase three,prod_insert (notMem_erase 3 T),mul_pow]
    calc _ ≤ 3^2*(6*b^3) := Nat.mul_le_mul_left _ base
         _ = _ := by ring
  · rw [erase_eq_of_notMem three] at base
    omega

theorem large_cubic_of_rows {n b B : ℕ} {S : Finset ℕ} (D : Data n S)
    (ba : b∣padicValNat 2 n) (rows : HasRows b) :
    let L := (2^b+1).primeFactors.filter (fun q => 1000000000<q)
    (∀q∈L,q≤B) → (2^b+1)^2 ≤ 54*b^3*(B^L.card)^2 := by
  classical
  let F := (2^b+1).primeFactors
  let T := F.filter (·≤1000000000)
  let L := F.filter (fun q => 1000000000<q)
  change (∀q∈L,q≤B) → (2^b+1)^2 ≤ 54*b^3*(B^L.card)^2
  intro bounded
  have sb : (∏q∈T,q)^2≤54*b^3 := small_cubic_of_rows D ba rows
  have lb : (∏q∈L,q)≤B^L.card := by
    calc (∏q∈L,q) ≤ ∏_q∈L,B := prod_le_prod' bounded
         _ = B^L.card := by simp
  have split : T∪L=F := by
    ext q
    change (q∈F.filter (·≤1000000000) ∪ F.filter (fun z => 1000000000<z)) ↔ q∈F
    by_cases le : q≤1000000000 <;> simp [le,show (1000000000<q) ↔ ¬q≤1000000000 by omega]
  have dis : Disjoint T L := disjoint_left.mpr (fun _ m1 m2 => (mem_filter.mp m2).2.not_ge (mem_filter.mp m1).2)
  have eq : 2^b+1=(∏q∈T,q)*(∏q∈L,q) := by
    rw [←prod_union dis,split]
    exact (Nat.prod_primeFactors_of_squarefree ((seed_squarefree D).squarefree_of_dvd (binary_lift D ba))).symm
  calc (2^b+1)^2 = (∏q∈T,q)^2*(∏q∈L,q)^2 := by rw [eq,mul_pow]
       _ ≤ _ := Nat.mul_le_mul sb (Nat.pow_le_pow_left lb 2)
end FiveBothOrders
#print axioms FiveBothOrders.small_cubic_of_rows
#print axioms FiveBothOrders.large_cubic_of_rows
