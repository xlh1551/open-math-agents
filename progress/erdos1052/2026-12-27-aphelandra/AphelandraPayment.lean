import AphelandraBase
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n t Q r : ℕ} {S : Finset ℕ}

-- A specialization of FermatSquarefreeSources.prime_factor_not_one.
theorem aph_not_one (pos : 0<Q) (bad : Q%8≠1) : ∃ r : ℕ,r.Prime ∧ r∣Q ∧ r%8≠1 := by
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
    have prime := Nat.minFac_prime (by omega : Q≠1)
    have div := Nat.minFac_dvd Q
    by_cases one : Q.minFac%8=1
    · obtain ⟨a,eq⟩ := div
      have ap := Nat.pos_of_mul_pos_left (show 0<Q.minFac*a by rw [←eq];exact pos)
      have lt : a<Q := calc
        _ = 1*a := by rw [one_mul]
        _ < Q.minFac*a := Nat.mul_lt_mul_of_pos_right prime.one_lt ap
        _ = Q := eq.symm
      have miss : a%8≠1 := by
        intro h
        apply bad
        exact (congrArg (fun x : ℕ => x%8) eq).trans (by
          rw [Nat.mul_mod,one,h])
      obtain ⟨r,rp,ra,ne⟩ := ih a lt ap miss
      exact ⟨r,rp,ra.trans ((dvd_mul_left a Q.minFac).trans (dvd_of_eq eq.symm)),ne⟩
    exact ⟨Q.minFac,prime,div,one⟩

-- Binary residue argument from FiveNoFiveSourceResidues.binary_source_mod_eight.
theorem aph_eight (rp : r.Prime) (r2 : r≠2) (ot : Odd t) (hit : r∣2^t+1) :
    r%8=1 ∨ r%8=3 := by
  let : Fact r.Prime := ⟨rp⟩
  apply (ZMod.exists_sq_eq_neg_two_iff r2).mp
  obtain ⟨k,rfl⟩ := ot
  have v := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at v
  refine ⟨(2 : ZMod r)^(k+1),?_⟩
  rw [←pow_add,show k+1+(k+1)=(2*k+1)+1 by omega,pow_succ]
  linear_combination -2*v

-- Adapt FiveNoFiveSquarefreeSuppliers.supplies_repeated_residue.
theorem aph_supplier (D : Data n S) (rm : r∈ordinary n S) (r3 : r≠3) (res : r%8=3) :
    ∃ z∈S,z%3=2 ∧ z∣r+1 := by
  obtain ⟨pm,r2,ns⟩ := mem_filter.mp rm
  obtain ⟨rp,rn,_⟩ := Nat.mem_primeFactors.mp pm
  have mod := D.simpleResidue r pm r2 (simple D rp r2 rn ns)
  have no : ¬3∣r := fun d => r3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp d).symm
  let k := (r+1)/4
  have h4 : r+1=4*k := by unfold k;omega
  have mk : k%3=2 := by omega
  obtain ⟨z,zp,zk,zr⟩ := exists_prime_mod3 k mk
  have z2 : z≠2 := by rintro rfl;unfold k at zk;omega
  have dv : z∣r+1 := by rw [h4];exact dvd_mul_of_dvd_right zk _
  have zn := ordinary_successor D rp r2 ns rn zp z2 dv
  have inside : z∈S := Classical.byContradiction fun out => bad_residue D zp z2 zr out zn
  exact ⟨z,inside,zr,dv⟩

theorem aph_paid (D : Data n S) (seed : AphSeed n S t) (big : 13≤t)
    (ot : Odd t) (eq : 2^t+1=3*Q) :
    ∃ r : ℕ,r.Prime ∧ r∣Q ∧ r%8=3 ∧ ∃ z∈S,z%3=2 ∧ z∣r+1 := by
  have eight : 8∣2^t := pow_dvd_pow 2 (by omega : 3≤t)
  have res : Q%8=3 := by omega
  obtain ⟨r,rp,dv,ne⟩ := aph_not_one (by omega : 0<Q) (by omega)
  have hit : r∣2^t+1 := by rw [eq];exact dvd_mul_of_dvd_right dv _
  have rm := (mem_filter.mp (seed.inside r rp hit)).1
  have r2 := (mem_filter.mp rm).2.1
  have r3 : r≠3 := by
    rintro rfl
    have sq := aph_squarefree D seed (by omega)
    rw [eq] at sq
    exact Nat.squarefree_iff_prime_squarefree.mp sq 3 Nat.prime_three (Nat.mul_dvd_mul_left 3 dv)
  have mod := (aph_eight rp r2 ot hit).resolve_left ne
  exact ⟨r,rp,dv,mod,aph_supplier D rm r3 mod⟩

#print axioms aph_not_one
#print axioms aph_eight
#print axioms aph_supplier
#print axioms aph_paid

end FiveSeedForest
