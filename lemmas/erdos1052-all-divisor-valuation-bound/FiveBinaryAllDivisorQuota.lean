import FiveBinaryBlockPayment
import FiveBinaryPrimePowerQuota
namespace FiveSeedForest
open FiveNoFive FiveSuccessorCatalog FermatSquarefree Finset
set_option maxHeartbeats 3000000

theorem squarefree_paid {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (da : d∣padicValNat 2 n) (hi : 1<d) (sf : Squarefree d) :
    ∃s∈S, s%3=2 ∧ 0<charge (blockForest n S d) s := by
  classical
  let a:=padicValNat 2 n
  have res:=D.residue
  have odd : Odd a := Nat.odd_iff.mpr (by dsimp [a];omega)
  obtain ⟨q,mem,ord⟩:=squarefree_index_supplier D da hi sf
  obtain ⟨qm,_,seedq,s,sm,mod3,sd⟩:=mem_filter.mp mem
  have qp:=Nat.prime_of_mem_primeFactors (mem_filter.mp qm).1
  change q∣2^a+1 at seedq
  rw [←block_product odd] at seedq
  obtain ⟨e,em,ed⟩:=qp.prime.exists_mem_finset_dvd seedq
  have o:=block_order qp ed (Nat.dvd_of_mem_divisors em) odd (seed_squarefree D)
  have same : e=d := by omega
  subst e
  let T:=blockForest n S d
  have qt : q∈T := mem_filter.mpr ⟨qm,q,qm,ed,Relation.ReflTransGen.refl⟩
  have div:=sd.trans (dvd_prod_of_mem (fun u : ℕ => u+1) qt)
  have nz : shiftProduct T≠0 := (prod_pos fun r (_ : r∈T) => Nat.succ_pos r).ne'
  exact ⟨s,sm,mod3,((D.repeated s).mp sm).1.factorization_pos_of_dvd nz div⟩

theorem all_nontrivial_blocks_paid {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (da : d∣padicValNat 2 n) (hi : 1<d) :
    ∃s∈S,0<charge (blockForest n S d) s := by
  by_cases sf : Squarefree d
  · obtain ⟨s,sm,_,h⟩:=squarefree_paid D da hi sf
    exact ⟨s,sm,h⟩
  · exact nonsquarefree_paid D da hi sf

/-- Every divisor of the binary exponent except 1 uses at least one distinct
occurrence among the five odd repeated primes. -/
theorem divisor_count_budget {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    (padicValNat 2 n).divisors.card≤1+∑s∈S,n.factorization s := by
  classical
  let a:=padicValNat 2 n
  let J:=a.divisors.erase 1
  have res:=D.residue
  have ap : 0<a := by dsimp [a];omega
  have ids (d : ℕ) (m : d∈J) := Nat.dvd_of_mem_divisors (mem_of_mem_erase m)
  have paid (d : ℕ) (m : d∈J) : ∃s∈S,0<charge (blockForest n S d) s := by
    obtain ⟨ne,mem⟩:=mem_erase.mp m
    have pos:=Nat.pos_of_mem_divisors mem
    exact all_nontrivial_blocks_paid D (ids d m) (by omega)
  have budget:=paid_indices_budget D ids paid
  have count:=card_erase_add_one (Nat.one_mem_divisors.mpr ap.ne')
  change J.card+1=a.divisors.card at count
  change a.divisors.card≤_
  omega
end FiveSeedForest
#print axioms FiveSeedForest.squarefree_paid
#print axioms FiveSeedForest.all_nontrivial_blocks_paid
#print axioms FiveSeedForest.divisor_count_budget
