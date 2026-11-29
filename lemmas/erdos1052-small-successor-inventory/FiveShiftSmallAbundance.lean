import FiveShiftInventoryNumbers
import FiveShiftInventoryFinal
namespace FiveOrderSeparation
open FiveNoFive FiveSuccessorPool FiveSuccessorTransfer FermatSquarefree Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- An absolute abundance ceiling for the entire union of ordinary small prime
factors of R+1 over eligible prime indices in this one hypothetical n. -/
theorem all_small_successors {n : ℕ} {S T : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (covers : ∀q∈T, q.Prime ∧ q≠2 ∧ q≠11 ∧ q≤1000000000 ∧
      ∃p : ℕ,p.Prime ∧ p∣padicValNat 2 n ∧ (block p).Prime ∧ q∣block p+1) :
    T⊆residualPrimes ∧ T.card≤111 ∧ abundance T < 100001/100000 := by
  have sub : T⊆residualPrimes := by
    intro q qm
    obtain ⟨qp,n2,n11,cap,p,pp,pa,pr,qr⟩:=covers q qm
    rcases small_successor_inventory D big h13 pp pa pr qp qr cap with h|h|⟨d,_,pair⟩
    · exact (n2 h).elim
    · exact (n11 h).elim
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(d,q),pair,rfl⟩)
  have cap := card_le_card sub
  rw [residual_count] at cap
  refine ⟨sub,cap,lt_of_le_of_lt ?_ residual_abundance⟩
  apply prod_le_prod_of_subset_of_one_le sub
  · intros; positivity
  · intros; exact le_add_of_nonneg_right (by positivity)
end FiveOrderSeparation
#print axioms FiveOrderSeparation.all_small_successors
