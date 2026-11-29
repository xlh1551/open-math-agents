import UnitaryTwoSound
import UnitaryPoolComplete
namespace UnitaryPool.Two
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem covered (ps : List ℕ) (x y : ℕ) (all : survey ps x y=true)
    (S : Finset ℕ) (sub : S⊆ps.toFinset) :
    testTriple (x*(∏ p∈S,(p+1))) (y*(∏ p∈S,p))=true := by
  induction ps generalizing x y S with
  | nil =>
    have empty : S=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun p mem => by simpa using sub mem)
    simpa [empty,survey] using all
  | cons q qs ih =>
    rw [survey,Bool.and_eq_true] at all
    by_cases mem : q∈S
    · have smaller : S.erase q⊆qs.toFinset := by
        intro p pm
        obtain ⟨ne,inside⟩ := Finset.mem_erase.mp pm
        simpa [ne] using sub inside
      have cert := ih (x*(q+1)) (y*q) all.2 (S.erase q) smaller
      rw [←Finset.mul_prod_erase S (fun p => p+1) mem,←Finset.mul_prod_erase S (fun p : ℕ => p) mem]
      simpa only [Nat.mul_assoc] using cert
    · apply ih x y all.1 S
      intro p inside
      have ne : p≠q := fun e => mem (e ▸ inside)
      simpa [ne] using sub inside

theorem with_two_primes {n b c : ℕ} {ps : List ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (bm : b∈n.primeFactors) (cm : c∈n.primeFactors) (b2 : b≠2) (c2 : c≠2) (ne : b≠c)
    (all : survey ps 1 1=true)
    (rest : ∀ p∈n.primeFactors, p≠2 → p≠b → p≠c → p∈ps ∧ n.factorization p=1) :
    knownValue n=true := by
  let S := ((n.primeFactors.erase 2).erase b).erase c
  let a := n.factorization 2
  let j := n.factorization b
  let k := n.factorization c
  let A := 2^a
  let B := b^j
  let C := c^k
  let X := ∏ p∈S,(p+1)
  let Y := ∏ p∈S,p
  have zp := h.2.ne'
  have btn := two_dvd_of_isUnitaryPerfect h
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,btn,zp⟩
  have bpr := Nat.prime_of_mem_primeFactors bm
  have cpr := Nat.prime_of_mem_primeFactors cm
  have bmem := Finset.mem_erase.mpr ⟨b2,bm⟩
  have cmem := Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_erase.mpr ⟨c2,cm⟩⟩
  have info {p : ℕ} (m : p∈S) :
      p∈n.primeFactors ∧ p≠b ∧ p≠c ∧ p∈ps ∧ n.factorization p=1 := by
    obtain ⟨nc,inside⟩ := Finset.mem_erase.mp m
    obtain ⟨nb,inside⟩ := Finset.mem_erase.mp inside
    obtain ⟨n2,belong⟩ := Finset.mem_erase.mp inside
    exact ⟨belong,nb,nc,rest p belong n2 nb nc⟩
  have xp : 0<X := Finset.prod_pos (fun _ _ => by omega)
  have yp : 0<Y := Finset.prod_pos (fun _ pm => (Nat.prime_of_mem_primeFactors (info pm).1).pos)
  have actual := prod_primeFactors_pow_self zp
  have sigma := prod_eq_two_mul h
  rw [←Finset.mul_prod_erase _ _ two,←Finset.mul_prod_erase _ _ bmem,←Finset.mul_prod_erase _ _ cmem] at actual sigma
  have simp1 : (∏ p∈S,p^n.factorization p)=Y :=
    Finset.prod_congr rfl (fun p hp => by rw [(info hp).2.2.2.2,pow_one])
  have simp2 : (∏ p∈S,(1+p^n.factorization p))=X :=
    Finset.prod_congr rfl (fun p hp => by rw [(info hp).2.2.2.2,pow_one,Nat.add_comm])
  change A*(B*(C*(∏ p∈S,p^n.factorization p)))=n at actual
  change (1+A)*((1+B)*((1+C)*(∏ p∈S,(1+p^n.factorization p))))=2*n at sigma
  rw [simp1,←Nat.mul_assoc,←Nat.mul_assoc] at actual
  rw [simp2,←actual] at sigma
  have bal : (A+1)*(B+1)*(C+1)*X=2*(A*B*C)*Y := by
    simpa only [Nat.mul_assoc,Nat.add_comm 1] using sigma
  have copB : B.Coprime Y := by
    apply Nat.Coprime.pow_left
    exact Nat.coprime_prod_right_iff.mpr (fun p hp => (Nat.coprime_primes bpr
      (Nat.prime_of_mem_primeFactors (info hp).1)).mpr (info hp).2.1.symm)
  have copC : C.Coprime Y := by
    apply Nat.Coprime.pow_left
    exact Nat.coprime_prod_right_iff.mpr (fun p hp => (Nat.coprime_primes cpr
      (Nat.prime_of_mem_primeFactors (info hp).1)).mpr (info hp).2.2.1.symm)
  have bc : B.Coprime C := (((Nat.coprime_primes bpr cpr).mpr ne).pow_left j).pow_right k
  have ap := Nat.prime_two.factorization_pos_of_dvd zp btn
  have jp := bpr.factorization_pos_of_dvd zp (Nat.dvd_of_mem_primeFactors bm)
  have kp := cpr.factorization_pos_of_dvd zp (Nat.dvd_of_mem_primeFactors cm)
  have leaf : testTriple X Y=true := by
    have sub : S⊆ps.toFinset := fun p m => List.mem_toFinset.mpr (info m).2.2.2.1
    simpa only [Nat.one_mul] using covered ps 1 1 all S sub
  rw [←actual]
  rcases le_total B C with order|order
  · exact test_sound ap order bpr b2 cpr c2 jp kp rfl rfl copB (bc.symm.mul_right copC) xp yp bal leaf
  · have swap : (A+1)*(C+1)*(B+1)*X=2*(A*C*B)*Y := by
      simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using bal
    have v := test_sound ap order cpr c2 bpr b2 kp jp rfl rfl copC (bc.mul_right copB) xp yp swap leaf
    simpa only [A,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using v
end UnitaryPool.Two
