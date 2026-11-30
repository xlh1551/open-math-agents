import FiveShiftPathBound41
import FiveShiftPathBound53
namespace FiveOrderSeparation
open FiveNoFive FiveSuccessorPool FiveSuccessorTransfer FermatSquarefree Finset
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3200000

private def weight (c q : ℕ) := if q=191751361 then c else 1
private theorem table41 : residualKeys.all (fun t =>
    !FiveShiftPaths.Branch41.keep.contains t.2 || decide (t.2^2≤weight 1 t.2*t.1^3))=true := by decide +kernel
private theorem table53 : residualKeys.all (fun t =>
    !FiveShiftPaths.Branch53.keep.contains t.2 || decide (t.2^2≤weight 5 t.2*t.1^3))=true := by decide +kernel

theorem small_facts {p q : ℕ} (m : q∈smallSuccessors p) :
    q.Prime ∧ q≠2 ∧ q≠11 ∧ q≤1000000000 ∧ q∣block p+1 := by
  obtain ⟨h,cap⟩:=mem_filter.mp m
  obtain ⟨h11,h⟩:=mem_erase.mp h
  obtain ⟨h2,h⟩:=mem_erase.mp h
  exact ⟨Nat.prime_of_mem_primeFactors h,h2,h11,cap,Nat.dvd_of_mem_primeFactors h⟩

private theorem product_bound {u c : ℕ} {T : Finset ℕ} (f : ℕ→ℕ) (pos : 0<u) (hc : 1≤c)
    (inj : Set.InjOn f T) (inside : ∀q∈T,f q∈u.primeFactors)
    (pay : ∀q∈T,q^2≤weight c q*(f q)^3) :
    (∏q∈T,q)^2 ≤ c*(∏d∈u.primeFactors,d)^3 := by
  classical
  have sub : T.image f ⊆ u.primeFactors := by
    intro d dm
    obtain ⟨q,qm,rfl⟩:=mem_image.mp dm
    exact inside q qm
  have mass : (∏q∈T,f q)≤∏d∈u.primeFactors,d := by
    have bij : (∏d∈T.image f,d)=(∏q∈T,f q) := prod_image (f:=fun d : ℕ => d) inj
    rw [←bij]
    apply Nat.le_of_dvd
    · exact prod_pos (fun d dm => (Nat.prime_of_mem_primeFactors dm).pos)
    · apply prod_dvd_prod_of_subset _ _ _ sub
  have extra : (∏q∈T,weight c q)≤c := by
    simp only [weight,prod_ite_eq' T 191751361 (fun _ => c)]
    split <;> omega
  calc (∏q∈T,q)^2 = ∏q∈T,q^2 := (prod_pow ..).symm
       _ ≤ ∏q∈T,(weight c q*(f q)^3) := prod_le_prod' pay
       _ = (∏q∈T,weight c q)*(∏q∈T,f q)^3 := by rw [prod_mul_distrib,prod_pow]
       _ ≤ _ := Nat.mul_le_mul extra (Nat.pow_le_pow_left mass 3)

/-- For an eligible prime block, the product of its ordinary small successors
grows at most as the three-halves power of the radical of the normalized shift. -/
theorem small_radical_bound {n p : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (pp : p.Prime) (pa : p∣padicValNat 2 n) (pr : (block p).Prime) :
    (∏q∈smallSuccessors p,q)^2 ≤ (if S={11,17,19,41,79} then 1 else 5)*
      (∏d∈((p-2)/5).primeFactors,d)^3 := by
  classical
  let u:=(p-2)/5
  let T:=smallSuccessors p
  obtain ⟨_,_,res,_,_⟩:=prime_shift_profile D pp pa pr
  change u%6=1 at res
  obtain ⟨f,inj,spec⟩:=small_order_injection D big h13 pp pa pr
  have covers (q : ℕ) (m : q∈T) : q.Prime ∧ q≠2 ∧ q≠11 ∧ q≤1000000000 ∧
      ∃j : ℕ,j.Prime ∧ j∣padicValNat 2 n ∧ (block j).Prime ∧ q∣block j+1 := by
    obtain ⟨qp,h2,h11,cap,dv⟩:=small_facts m
    exact ⟨qp,h2,h11,cap,p,pp,pa,pr,dv⟩
  have pair (q : ℕ) (qm : q∈T) : (f q,q)∈residualKeys := by
    obtain ⟨qp,h2,h11,cap,dv⟩:=small_facts qm
    obtain ⟨mem,ord⟩:=spec q qm
    obtain ⟨dp,du,_⟩:=Nat.mem_primeFactors.mp mem
    rcases successor_split D pp pa pr qp dv with eq|eq|⟨om,_⟩
    · exact (h2 eq).elim
    · exact (h11 eq).elim
    · exact surviving_pair D big h13 pp pa pr du dp.one_lt om cap ord
  apply product_bound f (by omega : 0<u) (by split <;> decide) inj (fun q m => (spec q m).1)
  intro q qm
  rcases D.shape with sh|sh
  · have mem:=List.mem_toFinset.mp ((FiveShiftPaths.Branch41.branch_bound D sh big h13 covers).1 qm)
    have h:=List.all_eq_true.mp table41 (f q,q) (pair q qm)
    simpa [sh,mem] using h
  · have mem:=List.mem_toFinset.mp ((FiveShiftPaths.Branch53.branch_bound D sh big h13 covers).1 qm)
    have h:=List.all_eq_true.mp table53 (f q,q) (pair q qm)
    have neq : S≠{11,17,19,41,79} := by rw [sh];decide
    simpa [neq,mem] using h
end FiveOrderSeparation
#print axioms FiveOrderSeparation.small_radical_bound
