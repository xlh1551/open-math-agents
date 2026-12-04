import FiveHigh41Forces487
import FiveHigh41Forces631
import FiveHigh41Forces967
import FiveNoFiveLargeSources
import FiveOddComplete

namespace FiveNoFive

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- Every small ordinary prime other than the possible small binary
sources has a unique ordinary supplier on the 41 support. -/
theorem high41_small_ordinary_supplier {n q : ℕ} {S : Finset ℕ}
    (D : Data n S) (shape : S={11,17,19,41,79})
    (big : 25≤padicValNat 2 n) (h13 : 13∣n)
    (qp : q.Prime) (q2 : q≠2) (qS : q∉S) (qN : q∣n)
    (cut : q≤100000) (q3 : q≠3) (q43 : q≠43) (q11923 : q≠11923) :
    ∃! p : ℕ, p∈ordinary n S ∧ q∣p+1 := by
  have four : 4∣n.factorization 11 :=
    (by decide : 4∣2048).trans (exp11_2048_of_41 D shape big h13)
  have noSpecial : ¬q∣specialProduct n S := by
    intro h
    rcases (exact_small_special_primes D big h13 four qp q2 cut).mp h with a|a|a
    · exact q3 a
    · exact q43 a.1
    · exact q11923 a.1
  have total : q∣∏ p∈n.primeFactors, (1+p^n.factorization p) := by
    rw [prod_eq_two_mul D.perfect]
    exact qN.trans (dvd_mul_left n 2)
  obtain ⟨p,pN,contribution⟩ := qp.prime.exists_mem_finset_dvd total
  have out : p∉insert 2 S := fun mem => noSpecial
    (contribution.trans (Finset.dvd_prod_of_mem (fun z => 1+z^n.factorization z) mem))
  have p2 : p≠2 := fun e => out (e ▸ mem_insert_self _ _)
  have pS : p∉S := fun m => out (mem_insert_of_mem m)
  have hp := simple D (Nat.prime_of_mem_primeFactors pN) p2 (Nat.dvd_of_mem_primeFactors pN) pS
  refine ⟨p,⟨mem_filter.mpr ⟨pN,p2,pS⟩,by
    simpa only [hp,pow_one,Nat.add_comm 1] using contribution⟩,?_⟩
  intro r hr
  obtain ⟨rN,r2,rS⟩ := mem_filter.mp hr.1
  have er := simple D (Nat.prime_of_mem_primeFactors rN) r2 (Nat.dvd_of_mem_primeFactors rN) rS
  by_contra different
  apply separated D rN pN different qp q2 qS _ contribution
  simpa only [er,pow_one,Nat.add_comm 1] using hr.2

/-- The three forced primes give three supplier conditions. A single
ordinary prime serving two of them exceeds the whole certified band. -/
theorem high41_supplier_roots {n : ℕ} {S : Finset ℕ}
    (D : Data n S) (shape : S={11,17,19,41,79})
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) :
    (∀ q∈({487,631,967}:Finset ℕ), ∃! p : ℕ, p∈ordinary n S ∧ q∣p+1) ∧
    ∀ q∈({487,631,967}:Finset ℕ), ∀ r∈({487,631,967}:Finset ℕ), q≠r →
      ∀ p∈ordinary n S, q∣p+1 → r∣p+1 → 524287<p := by
  constructor
  · intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl
    · exact high41_small_ordinary_supplier D shape big h13 (by norm_num1) (by decide)
        (outside_actual D (by decide)) (FiveHigh41Forces487.forced D shape big h13)
        (by decide) (by decide) (by decide) (by decide)
    · exact high41_small_ordinary_supplier D shape big h13 (by norm_num1) (by decide)
        (outside_actual D (by decide)) (FiveHigh41Forces631.forced D shape big h13)
        (by decide) (by decide) (by decide) (by decide)
    · exact high41_small_ordinary_supplier D shape big h13 (by norm_num1) (by decide)
        (outside_actual D (by decide)) (FiveHigh41Forces967.forced D shape big h13)
        (by decide) (by decide) (by decide) (by decide)
  · intro q hq r hr different p hp qd rd
    have joint : q.Coprime r ∧ (q*r).Coprime 2 ∧ 524288 < q*r*2 := by
      simp only [mem_insert,mem_singleton] at hq hr
      rcases hq with rfl|rfl|rfl <;> rcases hr with rfl|rfl|rfl <;>
        first | exact (different rfl).elim | decide
    have pN := (mem_filter.mp hp).1
    have p2 := (mem_filter.mp hp).2.1
    have even := even_iff_two_dvd.mp ((Nat.prime_of_mem_primeFactors pN).odd_of_ne_two p2).add_one
    have mul := joint.2.1.mul_dvd_of_dvd_of_dvd
      (joint.1.mul_dvd_of_dvd_of_dvd qd rd) even
    have bound := Nat.le_of_dvd (Nat.succ_pos p) mul
    omega

/-- The checked cover identifies the least possible ordinary supplier
for each of the three newly required primes. -/
theorem high41_supplier_lower_bounds {n p : ℕ} {S : Finset ℕ}
    (D : Data n S) (shape : S={11,17,19,41,79})
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (pm : p∈ordinary n S) :
    (487∣p+1 → 15583≤p) ∧ (631∣p+1 → 23977≤p) ∧ (967∣p+1 → 1933≤p) := by
  by_cases smallP : p≤524287
  · have bounds : high41Keep.all (fun r => decide
        ((487∣r+1 → 15583≤r) ∧ (631∣r+1 → 23977≤r) ∧ (967∣r+1 → 1933≤r)))=true :=
      by decide +kernel
    have inside := high41_cover D (shape.trans (by decide)) big h13 (mem_filter.mpr ⟨pm,smallP⟩)
    exact of_decide_eq_true (List.all_eq_true.mp bounds p (List.mem_toFinset.mp inside))
  · exact ⟨fun _ => by omega,fun _ => by omega,fun _ => by omega⟩

/-- Since 487 is forced and 487+1=8·61, it uses the unique
ordinary supplier position at 61. -/
theorem high41_supplier_of_61 {n p : ℕ} {S : Finset ℕ}
    (D : Data n S) (shape : S={11,17,19,41,79})
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (pm : p∈ordinary n S)
    (supplies : 61∣p+1) : p=487 :=
  ordinary_owner D (by norm_num1 : Nat.Prime 61) (by decide)
    (outside_actual D (by decide)) (by norm_num1 : Nat.Prime 487) (by decide)
    (outside_actual D (by decide)) (FiveHigh41Forces487.forced D shape big h13)
    (by decide) p pm supplies

#print axioms high41_supplier_of_61
#print axioms high41_small_ordinary_supplier
#print axioms high41_supplier_roots
#print axioms high41_supplier_lower_bounds

end FiveNoFive
