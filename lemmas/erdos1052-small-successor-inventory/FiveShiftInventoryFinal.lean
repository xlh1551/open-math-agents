import FiveShiftedPrimeKeyAll
import FiveInventoryTreeOneAll
import FiveInventoryTreeFiveAll
import FiveSmallSuccessorCount
namespace FiveOrderSeparation
open FiveNoFive FiveSuccessorPool FiveSuccessorTransfer FermatSquarefree Finset
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

private theorem blocked_keys : inventoryBlocks = primekeyExcludedTable := by decide +kernel

theorem surviving_pair {n p d q : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (pp : p.Prime) (pa : p∣padicValNat 2 n) (pr : (block p).Prime)
    (du : d∣(p-2)/5) (one : 1<d) (om : q∈ordinary n S) (cap : q≤1000000000)
    (ord : orderOf (-2:ZMod q)=d ∨ orderOf (-2:ZMod q)=5*d) : (d,q)∈residualKeys := by
  let u := (p-2)/5
  obtain ⟨_,_,res,five,_⟩ := prime_shift_profile D pp pa pr
  change u%6=1 at res
  have od : Odd u := Nat.odd_iff.mpr (by omega)
  have cop : u.Coprime 30 :=
    ((Nat.coprime_two_right.mpr od).mul_right (Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3∣u by omega)).symm).mul_right
      (Nat.prime_five.coprime_iff_not_dvd.mpr five).symm
  have qp := Nat.prime_of_mem_primeFactors (mem_filter.mp om).1
  obtain ⟨a,b⟩:=small_order_lookup D big h13 (cop.of_dvd_left du) (od.of_dvd_nat du) om cap
  have prime : d.Prime := by
    by_contra comp
    exact (Nat.not_lt.mpr cap) (composite_orders_large D big h13 pp pa pr du one comp om ord)
  have blocked : d∉inventoryBlocks := by
    rw [blocked_keys]
    exact fun m => primekeyExcludedTable_spec d m D pp pa pr du
  have test : classOK d q=true := by
    rcases ord with h|h
    · exact FiveInventoryTrees.One.of_lookup _ FiveInventoryTrees.One.all_ok d q qp.ne_zero (by simpa only [one_mul] using a h)
    · exact FiveInventoryTrees.Five.of_lookup _ FiveInventoryTrees.Five.all_ok d q qp.ne_zero (b h)
  simpa [classOK,prime.ne_one,component_allowed D pp pa pr du,blocked,prime.minFac_eq] using test

theorem small_successor_inventory {n p q : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (pp : p.Prime) (pa : p∣padicValNat 2 n) (pr : (block p).Prime) (qp : q.Prime)
    (qr : q∣block p+1) (cap : q≤1000000000) :
    q=2 ∨ q=11 ∨ ∃d : ℕ, d∣(p-2)/5 ∧ (d,q)∈residualKeys := by
  rcases successor_split D pp pa pr qp qr with h|h|⟨om,d,du,hi,ord⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨d,du,surviving_pair D big h13 pp pa pr du hi om cap ord⟩)
end FiveOrderSeparation
#print axioms FiveOrderSeparation.surviving_pair
#print axioms FiveOrderSeparation.small_successor_inventory
