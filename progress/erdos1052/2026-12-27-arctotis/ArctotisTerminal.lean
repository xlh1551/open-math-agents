import ArctotisImports

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q r : ℕ} {S Y : Finset ℕ}

theorem arc_ordinary (n : ℕ) (S : Finset ℕ) : anchorForest n S⊆ordinary n S :=
  (erase_subset _ _).trans (filter_subset _ _)

theorem arc_paid (D : Data n S) (m : r∈S) (dv : r∣q+1) :
    0<oddCost S {q} := by
  have pos := ((D.repeated r).mp m).1.factorization_pos_of_dvd (Nat.succ_ne_zero q) dv
  apply lt_of_lt_of_le _ (single_le_sum (f:=charge {q}) (fun _ _ => Nat.zero_le _) m)
  rw [singleton_charge]
  exact pos

-- Reachability follows FiveBinarySeedForest. The removed vertex 3
-- cannot occur as the child of an ordinary vertex other than itself.
theorem arc_child (D : Data n S) (qm : q∈anchorForest n S)
    (rp : r.Prime) (r2 : r≠2) (dv : r∣q+1) :
    r∈ordinaryChildren (anchorForest n S) q ∨ 0<oddCost S {q} := by
  by_cases m : r∈S
  · exact Or.inr (arc_paid D m dv)
  have qo := arc_ordinary n S qm
  obtain ⟨q3,source⟩ := mem_erase.mp qm
  have mod := ordinary_mod_three D qo q3
  have r3 : r≠3 := by rintro rfl;omega
  obtain ⟨qn,q2,qs⟩ := mem_filter.mp qo
  have rn := ordinary_successor D (Nat.prime_of_mem_primeFactors qn) q2 qs
    (Nat.dvd_of_mem_primeFactors qn) rp r2 dv
  have ro : r∈ordinary n S :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rp,rn,D.perfect.2.ne'⟩,r2,m⟩
  obtain ⟨_,k,km,kd,path⟩ := mem_filter.mp source
  have parent : r∈sourceForest n S 2 :=
    mem_filter.mpr ⟨ro,k,km,kd,path.tail ⟨qo,ro,dv⟩⟩
  exact Or.inl (mem_filter.mpr ⟨mem_erase.mpr ⟨r3,parent⟩,dv⟩)

-- Adapt the product argument of FiveBinaryTerminalPayments.terminal_payment.
theorem arc_terminal (D : Data n S) (qm : q∈anchorForest n S)
    (empty : (ordinaryChildren (anchorForest n S) q).card=0)
    (zero : oddCost S {q}=0) : q∈hueMersenne (anchorForest n S) := by
  have sub : (q+1).primeFactors⊆({2} : Finset ℕ) := by
    intro r rm
    obtain ⟨rp,dv,_⟩ := Nat.mem_primeFactors.mp rm
    apply mem_singleton.mpr
    by_contra ne
    rcases arc_child D qm rp ne dv with child|paid
    · have := card_pos.mpr (show (ordinaryChildren (anchorForest n S) q).Nonempty from ⟨r,child⟩)
      omega
    omega
  refine mem_filter.mpr ⟨qm,?_⟩
  calc
    q+1 = ∏ r∈(q+1).primeFactors,r^(q+1).factorization r :=
      Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero q)
    _ = ∏ r∈({2} : Finset ℕ),r^(q+1).factorization r := by
      apply prod_subset sub
      intro r _ out
      have z : (q+1).factorization r=0 := by
        by_contra nz
        exact out (by simpa only [←Nat.support_factorization,Finsupp.mem_support_iff] using nz)
      rw [z,pow_zero]
    _ = 2^branchCost q := by simp only [prod_singleton,Nat.factorization_def _ Nat.prime_two,branchCost]

#print axioms arc_ordinary
#print axioms arc_paid
#print axioms arc_child
#print axioms arc_terminal

end FiveSeedForest
