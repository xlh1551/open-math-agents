import FiveSourcePartition
namespace FiveSeedForest
open FiveNoFive FiveSuccessorCatalog Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
set_option maxHeartbeats 2800000

noncomputable def sourcePayment (n : ℕ) (S : Finset ℕ) (s q : ℕ) :=
  (sourceFactor n s).factorization q + charge (sourceForest n S s) q

theorem factor_at_sources {n : ℕ} {S : Finset ℕ} (D : Data n S) (q : ℕ) :
    ∑s∈insert 2 S,sourcePayment n S s q=(2*n).factorization q := by
  classical
  let B:=insert 2 S
  let P:=ordinary n S
  have cover : B∪P=n.primeFactors := by
    ext b
    constructor
    · intro m
      exact (mem_union.mp m).elim (source_mem D) (fun ord => (mem_filter.mp ord).1)
    · intro m
      by_cases bs : b∈B
      · exact mem_union_left _ bs
      · have no:=not_or.mp (fun p => bs (mem_insert.mpr p))
        exact mem_union_right _ (mem_filter.mpr ⟨m,no⟩)
  have dis : Disjoint B P := disjoint_left.mpr (fun b bm pm => ordinary_not_source pm bm)
  have parts : Set.PairwiseDisjoint (↑B) (sourceForest n S) := fun i im j jm ne => source_forests_disjoint D im jm ne
  have sumCharge (U : Finset ℕ) : charge U q=∑r∈U,(r+1).factorization q :=
    Nat.factorization_prod_apply (fun x _ => Nat.succ_ne_zero x)
  have partition : (∑s∈B,charge (sourceForest n S s) q)=∑r∈P,(sourceFactor n r).factorization q := by
    simp_rw [sumCharge]
    rw [←sum_biUnion parts,←ordinary_source_partition D]
    exact sum_congr rfl (fun r m => by rw [ordinary_factor D m])
  have eq : (2*n).factorization q=∑b∈n.primeFactors,(sourceFactor n b).factorization q := by
    rw [←prod_eq_two_mul D.perfect]
    exact Nat.factorization_prod_apply (fun b _ => by dsimp [sourceFactor];omega)
  change (∑s∈B,((sourceFactor n s).factorization q+charge (sourceForest n S s) q))=_
  rw [sum_add_distrib,partition,←sum_union dis,cover,eq]

theorem source_balance {n s : ℕ} {S : Finset ℕ} (D : Data n S) (sm : s∈insert 2 S) :
    let T:=sourceForest n S s
    sourceFactor n s*shiftProduct T=(∏q∈insert 2 S,q^sourcePayment n S s q)*∏r∈T,r := by
  classical
  intro T
  let F:=sourceFactor n s
  let B:=insert 2 S
  let X:=F*shiftProduct T
  have fp : 0<F:=by dsimp [F,sourceFactor];omega
  have sp : 0<shiftProduct T:=prod_pos (fun r _ => Nat.succ_pos r)
  have xp : X≠0:=(Nat.mul_pos fp sp).ne'
  have sub : T⊆ordinary n S:=filter_subset _ _
  have nots : s∉T:=fun m => ordinary_not_source (sub m) sm
  have product : X∣2*n := by
    have subset : insert s T⊆n.primeFactors:=insert_subset (source_mem D sm) (fun _ m => (mem_filter.mp (sub m)).1)
    have h:=prod_dvd_prod_of_subset (insert s T) n.primeFactors (sourceFactor n) subset
    have id : (∏r∈T,sourceFactor n r)=shiftProduct T:=prod_congr rfl (fun r rm => ordinary_factor D (sub rm))
    rw [prod_insert nots,id] at h
    exact h.trans ((show (∏b∈n.primeFactors,sourceFactor n b)=2*n from prod_eq_two_mul D.perfect) ▸ dvd_refl _)
  have inT {q : ℕ} (qm : q∈X.primeFactors) (qb : q∉B) : q∈T := by
    obtain ⟨pr,div,_⟩:=Nat.mem_primeFactors.mp qm
    obtain ⟨q2,qs⟩:=not_or.mp (fun h => qb (mem_insert.mpr h))
    have om : q∈ordinary n S:=mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,to_n pr q2 (div.trans product),D.perfect.2.ne'⟩,q2,qs⟩
    rcases pr.dvd_mul.mp div with root|child
    · exact mem_filter.mpr ⟨om,q,om,root,Relation.ReflTransGen.refl⟩
    · obtain ⟨r,rm,edge⟩:=pr.prime.exists_mem_finset_dvd (show q∣∏r∈T,(r+1) from child)
      obtain ⟨_,k,km,rd,path⟩:=mem_filter.mp rm
      exact mem_filter.mpr ⟨om,k,km,rd,path.tail ⟨sub rm,om,edge⟩⟩
  have cover : X.primeFactors⊆B∪T:=fun q qm => by
    by_cases qb : q∈B
    · exact mem_union_left _ qb
    · exact mem_union_right _ (inT qm qb)
  have unit {r : ℕ} (rm : r∈T) : X.factorization r=1 := by
    obtain ⟨m,r2,rs⟩:=mem_filter.mp (sub rm)
    have rp:=Nat.prime_of_mem_primeFactors m
    have dvd : r∣X := by
      rcases seed_or_parent rm with root|⟨p,pm,step⟩
      · exact dvd_mul_of_dvd_left root _
      · exact dvd_mul_of_dvd_right (step.2.2.trans (dvd_prod_of_mem (fun q => q+1) pm)) _
    have low:=rp.factorization_pos_of_dvd xp dvd
    have hi:=(Nat.factorization_le_iff_dvd xp (mul_ne_zero (by decide : 2≠0) D.perfect.2.ne')).mpr product r
    rw [Nat.factorization_mul (by decide : 2≠0) D.perfect.2.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show ¬r∣2 from fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h)),zero_add,
      simple D rp r2 (Nat.dvd_of_mem_primeFactors m) rs] at hi
    omega
  have dis : Disjoint B T:=disjoint_left.mpr (fun q qb qt => ordinary_not_source (sub qt) qb)
  calc X = ∏q∈X.primeFactors,q^X.factorization q := Nat.prod_primeFactors_pow_factorization xp
       _ = ∏q∈B∪T,q^X.factorization q := by
        apply prod_subset cover
        intro q _ absent
        have z : X.factorization q=0 := by
          by_contra nz
          exact absent (by simpa only [←Nat.support_factorization,Finsupp.mem_support_iff] using nz)
        rw [z,pow_zero]
       _ = _ := by
        rw [prod_union dis]
        apply congrArg₂ (·*·)
        · apply prod_congr rfl
          intro q _
          rw [show X.factorization q=sourcePayment n S s q by
            exact DFunLike.congr_fun (Nat.factorization_mul fp.ne' sp.ne') q]
        · exact prod_congr rfl (fun q qm => by rw [unit qm,pow_one])
end FiveSeedForest
#print axioms FiveSeedForest.factor_at_sources
#print axioms FiveSeedForest.source_balance
