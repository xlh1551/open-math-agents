import AsclepiasLocal

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {p q r : ℕ} {S T W : Finset ℕ}

theorem asc_balance (m : T∈ascCandidates S p) :
    arnU p*shiftProduct T=ascPay S T*(∏ r∈T,r) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,eq,_⟩ := asc_mem.mp m
  exact eq

theorem asc_closed (m : T∈ascCandidates S p) (rp : r.Prime) (out : r∉insert 2 S)
    (dv : r∣arnU p*shiftProduct T) : r∈T := by
  rw [asc_balance m] at dv
  obtain ⟨sub,shape,_⟩ := asc_mem.mp m
  rcases rp.dvd_mul.mp dv with pay|inside
  · unfold ascPay at pay
    obtain ⟨s,sm,hit⟩ := rp.prime.exists_mem_finset_dvd pay
    have eq := (Nat.prime_dvd_prime_iff_eq rp (asc_base shape sm)).mp (rp.dvd_of_dvd_pow hit)
    exact (out (eq.symm ▸ sm)).elim
  obtain ⟨q,qm,hit⟩ := rp.prime.exists_mem_finset_dvd inside
  have eq := (Nat.prime_dvd_prime_iff_eq rp (asc_pool.mp (sub qm)).2.1).mp hit
  exact eq.symm ▸ qm

theorem asc_origin (m : T∈ascCandidates S p) (rm : r∈T) :
    r∣arnU p ∨ ∃ q∈T,r<q ∧ r∣q+1 := by
  have sub := (asc_mem.mp m).1
  obtain ⟨⟨rb,_⟩,rp,_⟩ := asc_pool.mp (sub rm)
  have dv : r∣arnU p*shiftProduct T := by
    rw [asc_balance m]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i : ℕ => i) rm) _
  rcases rp.dvd_mul.mp dv with hit|shifted
  · exact Or.inl hit
  obtain ⟨q,qm,hit⟩ :=
    rp.prime.exists_mem_finset_dvd (show r∣∏ q∈T,(q+1) from shifted)
  obtain ⟨⟨qb,_⟩,qp,_⟩ := asc_pool.mp (sub qm)
  exact Or.inr ⟨q,qm,asc_step qp (by omega) rp (by omega) hit,hit⟩

theorem asc_inside (m : T∈ascCandidates S p) :
    T⊆forest (ascPool S p) (arnU p) := by
  let P := ascPool S p
  let U := forest P (arnU p)
  have sub : T⊆P := (asc_mem.mp m).1
  by_contra bad
  have ne : (T \ U).Nonempty := Finset.sdiff_nonempty.mpr bad
  let r := (T \ U).max' ne
  obtain ⟨rm,out⟩ := mem_sdiff.mp ((T \ U).max'_mem ne)
  apply out
  rcases asc_origin m rm with hit|⟨q,qm,lt,dv⟩
  · exact mem_filter.mpr ⟨sub rm,r,sub rm,hit,Relation.ReflTransGen.refl⟩
  have own : q∈U := by
    by_contra no
    exact (not_le_of_gt lt) ((T \ U).le_max' _ (mem_sdiff.mpr ⟨qm,no⟩))
  obtain ⟨qo,k,ko,kd,path⟩ := mem_filter.mp own
  exact mem_filter.mpr ⟨sub rm,k,ko,kd,path.tail ⟨qo,sub rm,dv⟩⟩

theorem asc_forest (m : T∈ascCandidates S p) :
    T=forest (ascPool S p) (arnU p) := by
  refine Subset.antisymm (asc_inside m) ?_
  have keep : ∀ r∈ascPool S p,r∣arnU p*shiftProduct T → r∈T := by
    intro r rm
    obtain ⟨⟨big,_⟩,rp,_,out⟩ := asc_pool.mp rm
    apply asc_closed m rp
    intro base
    exact (mem_insert.mp base).elim (by omega) out
  intro r rm
  obtain ⟨ro,k,ko,kd,path⟩ := mem_filter.mp rm
  clear ro rm
  induction path with
  | refl => exact keep k ko (dvd_mul_of_dvd_left kd _)
  | @tail x y prev ed ih =>
    exact keep y ed.2.1 (dvd_mul_of_dvd_right
      (ed.2.2.trans (dvd_prod_of_mem (fun i : ℕ => i+1) ih)) _)

theorem asc_unique (ht : T∈ascCandidates S p) (hw : W∈ascCandidates S p) : T=W :=
  (asc_forest ht).trans (asc_forest hw).symm

theorem asc_card (S : Finset ℕ) (p : ℕ) : (ascCandidates S p).card≤1 :=
  card_le_one.mpr (fun _ ht _ hw => asc_unique ht hw)

#print axioms asc_balance
#print axioms asc_closed
#print axioms asc_origin
#print axioms asc_inside
#print axioms asc_forest
#print axioms asc_unique
#print axioms asc_card

end FiveSeedForest
