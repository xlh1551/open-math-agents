import BaptisiaFactor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n t q r f : ℕ} {S : Finset ℕ}

-- Even a repeated factor 11 in the complementary quotient pays twice.
theorem bap_double (D : Data n S) (m : r∈S) (hit : 11*r∣q+1) :
    2≤oddCost S {q} := by
  have p := ((D.repeated 11).mp (bap_eleven D)).1
  by_cases eq : 11=r
  · rw [←eq,←sq] at hit
    apply le_trans _ (single_le_sum (f:=charge {q}) (fun _ _ => Nat.zero_le _) (bap_eleven D))
    rw [singleton_charge]
    exact (p.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mp hit
  have rp := ((D.repeated r).mp m).1
  have first := p.factorization_pos_of_dvd (Nat.succ_ne_zero q)
    ((dvd_mul_right 11 r).trans hit)
  have second := rp.factorization_pos_of_dvd (Nat.succ_ne_zero q)
    ((dvd_mul_left r 11).trans hit)
  change 0<(q+1).factorization 11 at first
  change 0<(q+1).factorization r at second
  have sub : ({11,r} : Finset ℕ)⊆S := insert_subset (bap_eleven D) (singleton_subset_iff.mpr m)
  apply le_trans _ (sum_le_sum_of_subset (f:=charge {q}) sub)
  rw [sum_insert (show 11∉({r} : Finset ℕ) by simpa using eq),sum_singleton,
    singleton_charge,singleton_charge]
  omega

-- A new ordinary divisor of q+1 outside the retained child U(f)
-- cannot already be supplied by a vertex of the child's forest.
theorem bap_out (D : Data n S) (qo : q∈ordinary n S) (fresh : q∉arnForest n S f)
    (rp : r.Prime) (r2 : r≠2) (ns : r∉S) (hit : r*arnU f∣q+1) :
    r∉arnForest n S f := by
  have rd := (dvd_mul_right r (arnU f)).trans hit
  obtain ⟨qm,q2,qs⟩ := mem_filter.mp qo
  have qp := Nat.prime_of_mem_primeFactors qm
  intro m
  rcases seed_or_parent m with div|⟨s,sm,ed⟩
  · have twice : r^2∣1+q^n.factorization q := by
      rw [simple D qp q2 (Nat.dvd_of_mem_primeFactors qm) qs,pow_one,Nat.add_comm 1,sq]
      exact (Nat.mul_dvd_mul_left r div).trans hit
    have co := (Nat.coprime_two_right.mpr (rp.odd_of_ne_two r2)).pow_left 2
    exact ns ((D.repeated r).mpr ⟨rp,r2,co.dvd_of_dvd_mul_left (twice.trans (shift D qm))⟩)
  have ne : q≠s := fun e => fresh (e.symm ▸ sm)
  exact separated D qm (mem_filter.mp ed.1).1 ne rp r2 ns
    (arn_shifted_dvd D qo rd) (arn_shifted_dvd D ed.1 ed.2.2)

theorem bap_supply (D : Data n S) (qo : q∈ordinary n S) (rp : r.Prime) (mod : r%8=3)
    (ns : r∉S) (dv : r∣q+1) : r∈ordinary n S ∧ 0<oddCost S {r} := by
  obtain ⟨qm,q2,qs⟩ := mem_filter.mp qo
  have qp := Nat.prime_of_mem_primeFactors qm
  have qn := Nat.dvd_of_mem_primeFactors qm
  have qres := D.simpleResidue q qm q2 (simple D qp q2 qn qs)
  have r3 : r≠3 := by intro h;rw [h] at dv;omega
  have rn := ordinary_successor D qp q2 qs qn rp (by omega) dv
  have ro : r∈ordinary n S :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rp,rn,D.perfect.2.ne'⟩,by omega,ns⟩
  obtain ⟨s,sm,_,sd⟩ := aph_supplier D ro r3 mod
  exact ⟨ro,arc_paid D sm sd⟩

#print axioms bap_double
#print axioms bap_out
#print axioms bap_supply

end FiveSeedForest
