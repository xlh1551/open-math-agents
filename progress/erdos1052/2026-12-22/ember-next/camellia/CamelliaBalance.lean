import BayRead
import FiveBinarySingleCost
import FiveBinaryDirectParentGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

/-- The hypotheses of CedarFree with elmTree expanded. -/
def CamelliaFree (n : ℕ) (S : Finset ℕ) (d : ℕ) :=
  1<d ∧ d∣2^padicValNat 2 n+1 ∧ ¬3∣d ∧ oddCost S (forest (ordinary n S) d)=0

theorem camellia_three (D : Data n S) : 3∣2^padicValNat 2 n+1 := by
  have := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1

theorem camellia_balance (D : Data n S) (free : CamelliaFree n S d) :
    let U := forest (ordinary n S) d
    BayBalance U (charge U 2) d := by
  intro U
  have div := free.2.1
  have no2 : 2∉S := fun m => ((D.repeated 2).mp m).2.1 rfl
  have no3 : 3∉U := by
    intro h
    have mem : 3∈ordinary n S := (mem_filter.mp h).1
    have left : 3∈forest (ordinary n S) 3 :=
      mem_filter.mpr ⟨mem,3,mem,dvd_refl _,Relation.ReflTransGen.refl⟩
    exact disjoint_left.mp (disjoint_forests D (camellia_three D) div
      (Nat.prime_three.coprime_iff_not_dvd.mpr free.2.2.1)) left h
  refine ⟨fun p pm => Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp pm).1).1,
    fun p pm => ordinary_mod_three D (mem_filter.mp pm).1 (fun eq => no3 (eq ▸ pm)),?_,?_⟩
  · unfold charge shiftProduct bayCost
    exact Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)
  · have unit : (∏s∈S,s^charge U s)=1 := by
      apply prod_eq_one
      intro s sm
      have le : charge U s≤oddCost S U := single_le_sum (f:=charge U) (fun _ _ => Nat.zero_le _) sm
      have zero : oddCost S U=0 := free.2.2.2
      rw [show charge U s=0 by omega,pow_zero]
    have bal := forest_balance D div
    change d*shiftProduct U=(∏s∈insert 2 S,s^charge U s)*(∏p∈U,p) at bal
    rw [prod_insert no2,unit,mul_one] at bal
    exact bal.symm

#print axioms camellia_three
#print axioms camellia_balance

end FiveSeedForest
