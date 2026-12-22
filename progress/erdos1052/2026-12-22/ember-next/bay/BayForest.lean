import BayBalance

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {U : Finset ℕ}

theorem bay_inside (H : BayBalance U j d) (pm : p∈U) : bayKids p⊆U := by
  have dv : bayOdd p∣∏x∈U,x := by
    rw [bay_product H]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem bayOdd pm) _
  have nz : 0<∏x∈U,x := prod_pos fun x hx => (H.prime x hx).pos
  have sub := Nat.primeFactors_mono dv nz.ne'
  rw [Nat.primeFactors_prod H.prime] at sub
  exact sub

theorem bay_disjoint (H : BayBalance U j d) : (U : Set ℕ).PairwiseDisjoint bayKids := by
  intro p pm q qm ne
  have sub : ({p,q} : Finset ℕ)⊆U := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact pm
    · exact qm
  have dv := prod_dvd_prod_of_subset _ _ bayOdd sub
  rw [prod_insert (by simpa using ne),prod_singleton] at dv
  exact (Nat.coprime_of_squarefree_mul (Squarefree.squarefree_of_dvd dv
    (bay_squarefree H))).disjoint_primeFactors

theorem bay_expand (H : BayBalance U j d) (pm : p∈U) :
    p+1=2^bayCost p*(∏x∈bayKids p,x) := by
  have sq := Squarefree.squarefree_of_dvd (dvd_prod_of_mem bayOdd pm) (bay_squarefree H)
  unfold bayKids
  rw [Nat.prod_primeFactors_of_squarefree sq]
  exact bay_step p

theorem bay_forest (H : BayBalance U j d) :
    ∃F : NettleForest,F.nodes=U ∧ F.cost=bayCost ∧ F.kids=bayKids ∧
      F.width=j ∧ F.value=d := by
  let F : NettleForest := ⟨U,bayKids,bayCost,fun _ => bay_inside H,bay_disjoint H,
    fun p pm => (H.prime p pm).one_lt,H.residue,fun _ => bay_positive H,fun _ => bay_expand H⟩
  have width : F.width=j := H.width.symm
  refine ⟨F,rfl,rfl,rfl,width,?_⟩
  have eq := nettle_balance F
  rw [width] at eq
  apply Nat.eq_of_mul_eq_mul_right (show 0<∏p∈U,(p+1) from prod_pos fun p _ => Nat.succ_pos p)
  exact eq.symm.trans H.balance

#print axioms bay_inside
#print axioms bay_disjoint
#print axioms bay_expand
#print axioms bay_forest

end FiveSeedForest
