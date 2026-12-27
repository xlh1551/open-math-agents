import AsclepiasForest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {p q r d : ℕ} {S T : Finset ℕ}

theorem asc_reject (m : T∈ascCandidates S p) (rp : r.Prime) (out : r∉insert 2 S)
    (bad : r%3≠1) : ¬r∣arnU p*shiftProduct T := by
  intro dv
  have rm := asc_closed m rp out dv
  exact bad (asc_pool.mp ((asc_mem.mp m).1 rm)).2.2.1

theorem asc_reject_root (m : T∈ascCandidates S p) (rp : r.Prime)
    (out : r∉insert 2 S) (bad : r%3≠1) : ¬r∣arnU p := by
  intro dv
  exact asc_reject m rp out bad (dvd_mul_of_dvd_left dv _)

theorem asc_reject_child (m : T∈ascCandidates S p) (qm : q∈T) (rp : r.Prime)
    (out : r∉insert 2 S) (bad : r%3≠1) : ¬r∣q+1 := by
  intro dv
  exact asc_reject m rp out bad
    (dvd_mul_of_dvd_right (dv.trans (dvd_prod_of_mem (fun i : ℕ => i+1) qm)) _)

-- The rejected divisor need not be prime.
theorem asc_reject_divisor (m : T∈ascCandidates S p) (bad : d%3=2)
    (free : ∀ s∈insert 2 S,¬s∣d) : ¬d∣arnU p*shiftProduct T := by
  intro dv
  obtain ⟨r,rp,rd,rr⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 d bad
  exact asc_reject m rp (fun hit => free r hit rd) (by omega) (rd.trans dv)

#print axioms asc_reject
#print axioms asc_reject_root
#print axioms asc_reject_child
#print axioms asc_reject_divisor

end FiveSeedForest
