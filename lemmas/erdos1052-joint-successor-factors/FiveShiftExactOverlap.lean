import FiveShiftJointMass
namespace FiveOrderSeparation
open FiveNoFive FiveSuccessorPool FermatSquarefree Finset
set_option autoImplicit false
set_option maxHeartbeats 2700000

private theorem separate_successor {n p r q : ℕ} {S : Finset ℕ} (D : Data n S)
    (pp : p.Prime) (pa : p∣padicValNat 2 n) (pb : (block p).Prime)
    (rp : r.Prime) (ra : r∣padicValNat 2 n) (rb : (block r).Prime) (ne : p≠r)
    (qp : q.Prime) (n2 : q≠2) (n11 : q≠11) (d : q∣block p+1) (e : q∣block r+1) : False := by
  obtain ⟨pm,p2,ps⟩:=mem_filter.mp (prime_shift_profile D pp pa pb).1
  obtain ⟨rm,r2,rs⟩:=mem_filter.mp (prime_shift_profile D rp ra rb).1
  have different : block p≠block r := by
    intro eq
    have ep:=prime_block_formula pp (by have:=index_one_mod_six D pp pa;omega)
    have er:=prime_block_formula rp (by have:=index_one_mod_six D rp ra;omega)
    rw [eq] at ep
    exact ne (Nat.pow_right_injective (by decide : 2≤2) (show 2^p=2^r by omega))
  rcases successor_split D pp pa pb qp d with eq|eq|⟨om,_⟩
  · exact n2 eq
  · exact n11 eq
  · exact separated D pm rm different qp n2 (mem_filter.mp om).2.2
      (by simpa only [simple D pb p2 (Nat.dvd_of_mem_primeFactors pm) ps,pow_one,add_comm] using d)
      (by simpa only [simple D rb r2 (Nat.dvd_of_mem_primeFactors rm) rs,pow_one,add_comm] using e)

theorem small_families_disjoint {n : ℕ} {S I : Finset ℕ} (D : Data n S)
    (eligible : ∀p∈I,p.Prime ∧ p∣padicValNat 2 n ∧ (block p).Prime) :
    Set.PairwiseDisjoint (↑I) smallSuccessors := by
  intro p pm r rm ne
  obtain ⟨pp,pa,pb⟩:=eligible p pm
  obtain ⟨rp,ra,rb⟩:=eligible r rm
  apply disjoint_left.mpr
  intro q qm qr
  obtain ⟨qp,n2,n11,_,d⟩:=small_facts qm
  exact separate_successor D pp pa pb rp ra rb ne qp n2 n11 d (small_facts qr).2.2.2.2

private noncomputable def coreProduct (p : ℕ) := (∏q∈smallSuccessors p,q)*(∏q∈bigSuccessors p,q)

private theorem core_prime {p q : ℕ} (qp : q.Prime) (dv : q∣coreProduct p) :
    q≠2 ∧ q≠11 ∧ q∣block p+1 := by
  rcases qp.dvd_mul.mp dv with small|big
  · obtain ⟨x,xm,dx⟩:=qp.prime.exists_mem_finset_dvd small
    obtain ⟨xp,t,e,_,d⟩:=small_facts xm
    obtain rfl: q=x := (Nat.prime_dvd_prime_iff_eq qp xp).mp dx
    exact ⟨t,e,d⟩
  · obtain ⟨x,xm,dx⟩:=qp.prime.exists_mem_finset_dvd big
    obtain ⟨mem,cap⟩:=mem_filter.mp xm
    obtain ⟨xp,d,_⟩:=Nat.mem_primeFactors.mp mem
    obtain rfl : q=x := (Nat.prime_dvd_prime_iff_eq qp xp).mp dx
    exact ⟨by omega,by omega,d⟩

theorem exact_successor_gcd {n p r : ℕ} {S : Finset ℕ} (D : Data n S)
    (pp : p.Prime) (pa : p∣padicValNat 2 n) (pb : (block p).Prime)
    (rp : r.Prime) (ra : r∣padicValNat 2 n) (rb : (block r).Prime) (ne : p≠r) :
    Nat.gcd (block p+1) (block r+1)=44 := by
  have cop : (coreProduct p).Coprime (coreProduct r) := by
    apply Nat.coprime_of_dvd
    intro q qp dp dr
    obtain ⟨n2,n11,d⟩:=core_prime qp dp
    exact separate_successor D pp pa pb rp ra rb ne qp n2 n11 d (core_prime qp dr).2.2
  have form (k : ℕ) (kp : k.Prime) (ka : k∣padicValNat 2 n) (kb : (block k).Prime) :
      block k+1=44*coreProduct k := by
    simpa only [coreProduct,Nat.mul_assoc] using successor_product D kp ka kb
  rw [form p pp pa pb,form r rp ra rb,Nat.gcd_mul_left,cop.gcd_eq_one,mul_one]

theorem normalized_successor_product {n p : ℕ} {S : Finset ℕ} (D : Data n S)
    (pp : p.Prime) (pa : p∣padicValNat 2 n) (pb : (block p).Prime) :
    2^(p-2)+1=33*((∏q∈smallSuccessors p,q)*(∏q∈bigSuccessors p,q)) := by
  have form:=prime_block_formula pp (by have:=index_one_mod_six D pp pa;omega)
  have exp : 2^p=4*2^(p-2) := by
    conv_lhs => rw [show p=2+(p-2) by have:=pp.two_le;omega,pow_add]
    rfl
  have split:=successor_product D pp pa pb
  rw [Nat.mul_assoc] at split
  omega
end FiveOrderSeparation
#print axioms FiveOrderSeparation.small_families_disjoint
#print axioms FiveOrderSeparation.exact_successor_gcd
#print axioms FiveOrderSeparation.normalized_successor_product
