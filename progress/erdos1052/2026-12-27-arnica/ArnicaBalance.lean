import ArnicaLeaves

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


-- Reachability follows @tctx, Left to Solve PR #72340.
-- Generalize FiveBinarySeedForest.forest_balance to any positive clean
-- seed with the specified divisibility, regardless of its supplier.
theorem arn_balance {n F : ℕ} {S : Finset ℕ} (D : Data n S)
    (pos : 0<F) (clean : ∀ s∈insert 2 S,¬s∣F)
    (cap : F*shiftProduct (forest (ordinary n S) F)∣2*n) :
    let T:=forest (ordinary n S) F
    F*shiftProduct T = (∏s∈insert 2 S,s^(shiftProduct T).factorization s) * ∏q∈T,q := by
  classical
  let P:=ordinary n S
  let T:=forest P F
  let B:=insert 2 S
  let X:=F*shiftProduct T
  have sub : T⊆P := filter_subset _ _
  have fn : F≠0 := pos.ne'
  have mn : shiftProduct T≠0 := (prod_pos (fun r (_ : r∈T) => Nat.succ_pos r)).ne'
  have xn : X≠0 := mul_ne_zero fn mn
  have dv : X∣2*n := cap
  have inside {q : ℕ} (qp : q.Prime) (q2 : q≠2) (qs : q∉S) (qd : q∣X) : q∈T := by
    have om : q∈P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,to_n qp q2 (qd.trans dv),D.perfect.2.ne'⟩,q2,qs⟩
    rcases qp.dvd_mul.mp qd with root|next
    · exact mem_filter.mpr ⟨om,q,om,root,Relation.ReflTransGen.refl⟩
    · obtain ⟨r,rm,rd⟩:=qp.prime.exists_mem_finset_dvd (show q∣∏r∈T,(r+1) from next)
      obtain ⟨_,k,km,src,path⟩:=mem_filter.mp rm
      exact mem_filter.mpr ⟨om,k,km,src,path.tail ⟨sub rm,om,rd⟩⟩
  have outside {q : ℕ} (qm : q∈T) : X.factorization q=1 := by
    obtain ⟨mem,q2,qs⟩:=mem_filter.mp (sub qm)
    have qp:=Nat.prime_of_mem_primeFactors mem
    have divides : q∣X := by
      obtain ⟨_,k,km,kd,path⟩:=mem_filter.mp qm
      cases path with
      | refl => exact dvd_mul_of_dvd_left kd _
      | tail prev step =>
        have rm : _∈T:=mem_filter.mpr ⟨step.1,k,km,kd,prev⟩
        exact dvd_mul_of_dvd_right (step.2.2.trans (dvd_prod_of_mem (fun r : ℕ => r+1) rm)) _
    have lower:=qp.factorization_pos_of_dvd xn divides
    have upper:=(Nat.factorization_le_iff_dvd xn (mul_ne_zero (by decide : 2≠0) D.perfect.2.ne')).mpr dv q
    rw [Nat.factorization_mul (by decide : 2≠0) D.perfect.2.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show ¬q∣2 from fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h)),
      zero_add,simple D qp q2 (Nat.dvd_of_mem_primeFactors mem) qs] at upper
    omega
  have covers : X.primeFactors⊆B∪T := by
    intro q qm
    by_cases m : q∈B
    · exact mem_union_left _ m
    · obtain ⟨q2,qs⟩:=not_or.mp (fun h => m (mem_insert.mpr h))
      obtain ⟨pr,d,_⟩:=Nat.mem_primeFactors.mp qm
      exact mem_union_right _ (inside pr q2 qs d)
  have dis : Disjoint B T := by
    apply disjoint_left.mpr
    intro q m qt
    obtain ⟨_,q2,qs⟩:=mem_filter.mp (sub qt)
    exact (mem_insert.mp m).elim q2 qs
  change X=(∏s∈B,s^(shiftProduct T).factorization s)*∏q∈T,q
  calc X = ∏q∈X.primeFactors,q^X.factorization q := Nat.prod_primeFactors_pow_factorization xn
       _ = ∏q∈B∪T,q^X.factorization q := by
         apply prod_subset covers
         intro q _ hp
         have v : X.factorization q=0 := by
           by_contra h
           exact hp (by simpa only [←Nat.support_factorization,Finsupp.mem_support_iff] using h)
         simp [v]
       _ = _ := by
         rw [prod_union dis]
         apply congrArg₂ (·*·)
         · apply prod_congr rfl
           intro s sm
           simp only [X,Nat.factorization_mul fn mn,Finsupp.add_apply,
             Nat.factorization_eq_zero_of_not_dvd (clean s sm),zero_add]
         · exact prod_congr rfl (fun q qm => by rw [outside qm,pow_one])

#print axioms arn_balance

end FiveSeedForest
