import FiveShiftExponentialMass
namespace FiveOrderSeparation
open FiveNoFive FiveSuccessorPool FermatSquarefree Finset
set_option autoImplicit false
set_option maxHeartbeats 3000000

private theorem parent_distinct {n p r : ℕ} {S : Finset ℕ} (D : Data n S)
    (pp : p.Prime) (pa : p∣padicValNat 2 n) (rp : r.Prime) (ra : r∣padicValNat 2 n)
    (ne : p≠r) : block p≠block r := by
  intro same
  have f:=prime_block_formula pp (by have:=index_one_mod_six D pp pa;omega)
  have g:=prime_block_formula rp (by have:=index_one_mod_six D rp ra;omega)
  exact ne (Nat.pow_right_injective (by decide : 2≤2) (show 2^p=2^r by omega))

theorem big_supplied {n p q : ℕ} {S : Finset ℕ} (D : Data n S) (pp : p.Prime)
    (pa : p∣padicValNat 2 n) (pr : (block p).Prime) (qm : q∈bigSuccessors p) :
    q∈large (ordinary n S) billionThreshold ∧ q∣1+(block p)^n.factorization (block p) := by
  obtain ⟨mem,gt⟩:=mem_filter.mp qm
  obtain ⟨qp,dv,_⟩:=Nat.mem_primeFactors.mp mem
  rcases successor_split D pp pa pr qp dv with eq|eq|⟨om,_⟩
  · omega
  · omega
  · obtain ⟨rm,r2,rs⟩:=mem_filter.mp (prime_shift_profile D pp pa pr).1
    exact ⟨mem_filter.mpr ⟨om,gt⟩,by
      simpa only [simple D pr r2 (Nat.dvd_of_mem_primeFactors rm) rs,pow_one,add_comm] using dv⟩

theorem large_families_disjoint {n : ℕ} {S I : Finset ℕ} (D : Data n S)
    (eligible : ∀p∈I,p.Prime ∧ p∣padicValNat 2 n ∧ (block p).Prime) :
    Set.PairwiseDisjoint (↑I) bigSuccessors := by
  intro p pm r rm ne
  obtain ⟨pp,pa,pr⟩:=eligible p pm
  obtain ⟨rp,ra,rr⟩:=eligible r rm
  apply disjoint_left.mpr
  intro q qm qr
  obtain ⟨large,dv⟩:=big_supplied D pp pa pr qm
  obtain ⟨_,dr⟩:=big_supplied D rp ra rr qr
  obtain ⟨qn,q2,qs⟩:=mem_filter.mp (mem_filter.mp large).1
  exact separated D (mem_filter.mp (prime_shift_profile D pp pa pr).1).1
    (mem_filter.mp (prime_shift_profile D rp ra rr).1).1 (parent_distinct D pp pa rp ra ne)
    (Nat.prime_of_mem_primeFactors qn) q2 qs dv dr

def massExponent (p : ℕ) := let u:=(p-2)/5; 5*u-u/128

/-- The exponential lower bounds for different eligible parents multiply
without counting any large ordinary prime twice. -/
theorem joint_mass {n : ℕ} {S I : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n) (h13 : 13∣n)
    (eligible : ∀p∈I,p.Prime ∧ p∣padicValNat 2 n ∧ (block p).Prime ∧ p≠7) :
    2^(∑p∈I,massExponent p) ≤ ∏q∈I.biUnion bigSuccessors,q := by
  have dis:=large_families_disjoint D (I:=I) (fun p pm => by
    obtain ⟨a,b,c,_⟩:=eligible p pm;exact ⟨a,b,c⟩)
  rw [prod_biUnion dis,←prod_pow_eq_pow_sum]
  apply prod_le_prod'
  intro p pm
  obtain ⟨pp,pa,pr,ne⟩:=eligible p pm
  exact (exponential_large_product D big h13 pp pa pr ne).le

theorem joint_mass_dvd {n : ℕ} {S I : Finset ℕ} (D : Data n S)
    (eligible : ∀p∈I,p.Prime ∧ p∣padicValNat 2 n ∧ (block p).Prime) :
    (∏q∈I.biUnion bigSuccessors,q)∣n := by
  apply Dvd.dvd.trans _ (Nat.prod_primeFactors_dvd n)
  apply prod_dvd_prod_of_subset
  intro q m
  obtain ⟨p,pm,qm⟩:=mem_biUnion.mp m
  obtain ⟨pp,pa,pr⟩:=eligible p pm
  exact (mem_filter.mp (mem_filter.mp (big_supplied D pp pa pr qm).1).1).1
end FiveOrderSeparation
#print axioms FiveOrderSeparation.large_families_disjoint
#print axioms FiveOrderSeparation.joint_mass
#print axioms FiveOrderSeparation.joint_mass_dvd
