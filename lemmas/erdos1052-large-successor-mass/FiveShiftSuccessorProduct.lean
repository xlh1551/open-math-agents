import FiveShiftDivisorSize
namespace FiveOrderSeparation
open FiveNoFive FiveSuccessorPool FermatSquarefree Finset
set_option autoImplicit false
set_option maxHeartbeats 2700000

noncomputable def bigSuccessors (p : ℕ) := (block p+1).primeFactors.filter (1000000000<·)

/-- Removing 2² and 11 leaves a squarefree product of distinct ordinary
primes, split exactly at the same threshold as the inventory. -/
theorem successor_product {n p : ℕ} {S : Finset ℕ} (D : Data n S) (pp : p.Prime)
    (pa : p∣padicValNat 2 n) (pr : (block p).Prime) :
    block p+1=44*(∏q∈smallSuccessors p,q)*(∏q∈bigSuccessors p,q) := by
  classical
  let u:=(p-2)/5
  let E:=2^(5*u)+1
  obtain ⟨om,shape,res,five,_⟩:=prime_shift_profile D pp pa pr
  change p-2=5*u at shape
  change u%6=1 at res
  have od : Odd (5*u) := Nat.odd_iff.mpr (by omega)
  have p2 := pp.two_le
  have form:=prime_block_formula pp (by have:=index_one_mod_six D pp pa; omega)
  have exp : 2^p=4*2^(5*u) := by
    conv_lhs => rw [show p=2+5*u by omega,pow_add]
    rfl
  have eq : 3*(block p+1)=4*E := by dsimp only [E];omega
  have sf : Squarefree E := (fivefold_profile D om res five (shift_hit D pp pa pr)).1
  have base : 33∣E := OddFiveSeeds.odd_divisor_seed (b:=2) od (dvd_mul_right 5 u)
  have nz : E≠0 := Nat.succ_ne_zero _
  have three : 3∈E.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,(by decide : 3∣33).trans base,nz⟩
  have eleven : 11∈E.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,(by decide : 11∣33).trans base,nz⟩
  have noTwo : ¬2∣E := by
    have h:=dvd_pow_self 2 (by omega : 5*u≠0)
    dsimp only [E];omega
  have noThree : ¬3∣block p+1 := by
    intro h
    have nine : 9∣4*E := eq ▸ Nat.mul_dvd_mul_left 3 h
    exact (Nat.squarefree_iff_prime_squarefree.mp sf 3 Nat.prime_three)
      ((by decide : Nat.Coprime 9 4).dvd_of_dvd_mul_left nine)
  have equiv (q : ℕ) (qp : q.Prime) (n2 : q≠2) (n3 : q≠3) : q∣E ↔ q∣block p+1 := by
    have no4 : ¬q∣4 := fun dv => n2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
      (qp.dvd_of_dvd_pow (show q∣2^2 from dv)))
    have no3 : ¬q∣3 := fun dv => n3 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp dv)
    constructor
    · intro h
      exact (qp.dvd_mul.mp (eq.symm ▸ (h.trans (dvd_mul_left E 4)))).resolve_left no3
    · intro h
      exact (qp.dvd_mul.mp (eq ▸ (h.trans (dvd_mul_left (block p+1) 3)))).resolve_left no4
  let F:=(E.primeFactors.erase 3).erase 11
  have split : smallSuccessors p ∪ bigSuccessors p=F := by
    ext q
    simp only [smallSuccessors,bigSuccessors,F,mem_union,mem_filter,mem_erase,Nat.mem_primeFactors]
    constructor
    · rintro (⟨⟨h11,h2,qp,dv,_⟩,_⟩ | ⟨⟨qp,dv,_⟩,cap⟩)
      · have h3 : q≠3 := fun e => noThree (e ▸ dv)
        exact ⟨h11,h3,qp,(equiv q qp h2 h3).mpr dv,nz⟩
      · exact ⟨by omega,by omega,qp,(equiv q qp (by omega) (by omega)).mpr dv,nz⟩
    · rintro ⟨h11,h3,qp,qe,_⟩
      have h2 : q≠2 := fun e => noTwo (e ▸ qe)
      have m:= (equiv q qp h2 h3).mp qe
      by_cases cap : q≤1000000000
      · exact Or.inl ⟨⟨h11,h2,qp,m,by omega⟩,cap⟩
      · exact Or.inr ⟨⟨qp,m,by omega⟩,by omega⟩
  have dis : Disjoint (smallSuccessors p) (bigSuccessors p) := disjoint_left.mpr (by
    intro q qm ql
    exact (mem_filter.mp ql).2.not_ge (small_facts qm).2.2.2.1)
  have eleven' : 11∈E.primeFactors.erase 3 := mem_erase.mpr ⟨by decide,eleven⟩
  have er : E=3*(11*∏q∈F,q) := by
    calc E = ∏q∈E.primeFactors,q := (Nat.prod_primeFactors_of_squarefree sf).symm
         _ = 3*∏q∈E.primeFactors.erase 3,q := (mul_prod_erase _ _ three).symm
         _ = _ := congrArg (3*·) (mul_prod_erase _ _ eleven').symm
  rw [←split,prod_union dis] at er
  rw [Nat.mul_assoc]
  omega

theorem large_successor_product {n p : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (pp : p.Prime) (pa : p∣padicValNat 2 n) (pr : (block p).Prime) :
    (block p+1)^2 ≤ (44^2*(if S={11,17,19,41,79} then 1 else 5))*
      (∏d∈((p-2)/5).primeFactors,d)^3*(∏q∈bigSuccessors p,q)^2 := by
  have h:=small_radical_bound D big h13 pp pa pr
  rw [successor_product D pp pa pr,mul_pow,mul_pow]
  calc _ ≤ (44^2*((if S={11,17,19,41,79} then 1 else 5)*(∏d∈((p-2)/5).primeFactors,d)^3))*
          (∏q∈bigSuccessors p,q)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
       _ = _ := by ac_rfl
end FiveOrderSeparation
#print axioms FiveOrderSeparation.successor_product
#print axioms FiveOrderSeparation.large_successor_product
