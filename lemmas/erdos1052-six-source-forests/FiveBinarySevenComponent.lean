import FiveBinarySmallLeafCatalog
namespace FiveSeedForest
open FiveNoFive FiveSuccessorCatalog FermatSquarefree Finset
set_option maxHeartbeats 2200000

theorem seventh_component {n : ℕ} {S : Finset ℕ} (D : Data n S) (seven : 7∣padicValNat 2 n) :
    blockForest n S 7={43} := by
  classical
  have eq : block 7=43 := by
    have h:=prime_block_formula (by decide : Nat.Prime 7) (by decide)
    norm_num at h
    omega
  have dvd : 43∣n := by
    apply to_n (by decide) (by decide)
    exact (show 43∣block 7 by rw [eq]).trans (((block_dvd (by decide : 0<7)).trans (binary_lift D seven)).trans (seed D))
  let P:=ordinary n S
  have root : 43∈P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,dvd,D.perfect.2.ne'⟩,by decide,outside_actual D (by decide)⟩
  have h11 : 11∈S := by rcases D.shape with h|h <;> rw [h] <;> decide
  have no {q : ℕ} (qm : q∈P) : ¬q∣43+1 := by
    obtain ⟨m,ne,ns⟩:=mem_filter.mp qm
    have pr:=Nat.prime_of_mem_primeFactors m
    intro h
    have tab : ∀t∈(44:ℕ).primeFactors,t=2 ∨ t=11 := by decide +kernel
    rcases tab q (Nat.mem_primeFactors.mpr ⟨pr,h,by decide⟩) with e|e
    · exact ne e
    · exact ns (e ▸ h11)
  ext q
  rw [mem_singleton]
  constructor
  · intro m
    obtain ⟨_,r,rm,rd,path⟩:=mem_filter.mp m
    have rp:=Nat.prime_of_mem_primeFactors (mem_filter.mp rm).1
    rw [eq] at rd
    have same:=(Nat.prime_dvd_prime_iff_eq rp (by decide : Nat.Prime 43)).mp rd
    subst r
    clear m rm rd rp
    induction path with
    | refl => rfl
    | tail _ step ih => exact False.elim (no step.2.1 ((ih step.1) ▸ step.2.2))
  · rintro rfl
    exact mem_filter.mpr ⟨root,43,root,eq ▸ dvd_refl _,Relation.ReflTransGen.refl⟩

theorem seventh_cost {n : ℕ} {S : Finset ℕ} (D : Data n S) (seven : 7∣padicValNat 2 n) :
    oddCost S (blockForest n S 7)=1 ∧ oddPrice S (blockForest n S 7)=11 := by
  rw [seventh_component D seven]
  simp only [oddCost,oddPrice,singleton_charge]
  rcases D.shape with h|h <;> rw [h] <;> decide +kernel
end FiveSeedForest
#print axioms FiveSeedForest.seventh_component
#print axioms FiveSeedForest.seventh_cost
