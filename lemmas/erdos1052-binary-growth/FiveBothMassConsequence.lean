import FiveBothWeights
import FiveBoth4507

namespace FiveBothOrders
open FiveNoFive Finset

def HasRows (a : ℕ) := ∀ {q : ℕ}, q.Prime → q≤1000000000 → q∣2^a+1 →
    ∃d,(d,q)∈allowed ∧ d∣a

theorem small_mass_of_classification {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (rows : HasRows (padicValNat 2 n)) :
    let a := padicValNat 2 n
    (∏q∈((2^a+1).primeFactors.filter (·≤1000000000)).erase 3,q) ≤ a^2 := by
  classical
  let a := padicValNat 2 n
  let F := ((2^a+1).primeFactors.filter (·≤1000000000)).erase 3
  have cover (q : ℕ) (m : q∈F) : ∃d,(d,q)∈allowed ∧ d∣a := by
    obtain ⟨pm,cap⟩ := mem_filter.mp (mem_erase.mp m).2
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pm
    exact rows pr cap dv
  have ex : 97378243∉F := fun m => exception_absent D
    (Nat.dvd_of_mem_primeFactors (mem_filter.mp (mem_erase.mp m).2).1)
  have one : (∏q∈F,scale q)=1 := by
    unfold scale
    rw [Finset.prod_ite_eq' F 97378243 (fun _ => 5),if_neg ex]
  have val := weighted_mass_of_rows (a:=a) (by dsimp [a];omega) all_weights cover
  change (∏q∈F,q)≤(∏q∈F,scale q)*a^2 at val
  simpa only [one,one_mul] using val

theorem large_mass_of_classification {n B : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (rows : HasRows (padicValNat 2 n)) :
    let a := padicValNat 2 n
    let L := (2^a+1).primeFactors.filter (fun q => 1000000000<q)
    (∀q∈L,q≤B) → 2^a+1 ≤ 3*a^2*B^L.card := by
  classical
  let a := padicValNat 2 n
  let F := (2^a+1).primeFactors
  let T := F.filter (·≤1000000000)
  let L := F.filter (fun q => 1000000000<q)
  change (∀ q∈L,q≤B) → 2^a+1 ≤ 3*a^2*B^L.card
  intro bounded
  have sb : (∏q∈T,q)≤3*a^2 := by
    have h := small_mass_of_classification D big rows
    change (∏q∈T.erase 3,q)≤a^2 at h
    by_cases three : 3∈T
    · rw [←insert_erase three,prod_insert (notMem_erase 3 T)]
      exact Nat.mul_le_mul_left 3 h
    · rw [erase_eq_of_notMem three] at h
      omega
  have lb : (∏q∈L,q)≤B^L.card := by
    calc (∏q∈L,q) ≤ ∏_q∈L,B := prod_le_prod' bounded
         _ = B^L.card := by simp
  have split : T∪L=F := by
    ext q
    change (q∈F.filter (·≤1000000000) ∪ F.filter (fun z => 1000000000<z)) ↔ q∈F
    by_cases le : q≤1000000000 <;> simp [le,show (1000000000<q) ↔ ¬q≤1000000000 by omega]
  have dis : Disjoint T L := disjoint_left.mpr (fun _ m1 m2 => (mem_filter.mp m2).2.not_ge (mem_filter.mp m1).2)
  calc 2^a+1 = ∏q∈F,q := (Nat.prod_primeFactors_of_squarefree (seed_squarefree D)).symm
       _ = (∏q∈T,q)*(∏q∈L,q) := by rw [←prod_union dis,split]
       _ ≤ _ := Nat.mul_le_mul sb lb

end FiveBothOrders
#print axioms FiveBothOrders.small_mass_of_classification
#print axioms FiveBothOrders.large_mass_of_classification
