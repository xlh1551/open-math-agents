import AntirrhinumComplete
import FermatClosureLucas

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n t p q r : ℕ} {S : Finset ℕ}

-- The last field keeps the original binary forest even after the index changes.
structure AphSeed (n : ℕ) (S : Finset ℕ) (t : ℕ) : Prop where
  dvd : 2^t+1∣n
  clean : ∀ r∈S,¬r∣2^t+1
  inside : ∀ r : ℕ,r.Prime → r∣2^t+1 → r∈forest (ordinary n S) (2^padicValNat 2 n+1)

theorem aph_ordinary (D : Data n S) (tp : 0<t) (div : 2^t+1∣n)
    (clean : ∀ r∈S,¬r∣2^t+1) (rp : r.Prime) (hit : r∣2^t+1) :
    r∈ordinary n S := by
  have r2 : r≠2 := by
    rintro rfl
    have := dvd_pow_self 2 tp.ne'
    omega
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rp,hit.trans div,D.perfect.2.ne'⟩,
    r2,fun m => clean r m hit⟩

theorem aph_initial (D : Data n S) : AphSeed n S (padicValNat 2 n) := by
  have tp : 0<padicValNat 2 n := by have := D.residue;omega
  have co : (2^padicValNat 2 n+1).Coprime 2 := by
    apply Nat.coprime_two_right.mpr
    have := dvd_pow_self 2 tp.ne'
    exact Nat.odd_iff.mpr (by omega)
  have div := co.dvd_of_dvd_mul_left (seed D)
  have clean : ∀ r∈S,¬r∣2^padicValNat 2 n+1 := fun _ m => repeated_avoids_seed D m
  refine ⟨div,clean,?_⟩
  intro r rp hit
  have rm := aph_ordinary D tp div clean rp hit
  exact mem_filter.mpr ⟨rm,r,rm,hit,Relation.ReflTransGen.refl⟩

theorem aph_restrict (seed : AphSeed n S t) (ot : Odd t) (dv : p∣t) : AphSeed n S p := by
  have lift := aty_lift ot dv
  exact ⟨lift.trans seed.dvd,fun r m hit => seed.clean r m (hit.trans lift),
    fun r rp hit => seed.inside r rp (hit.trans lift)⟩

theorem aph_squarefree (D : Data n S) (seed : AphSeed n S t) (tp : 0<t) :
    Squarefree (2^t+1) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro r rp dv
  have hit := (dvd_mul_right r r).trans dv
  have rm := aph_ordinary D tp seed.dvd seed.clean rp hit
  exact (mem_filter.mp rm).2.2 ((D.repeated r).mpr
    ⟨rp,(mem_filter.mp rm).2.1,by rw [sq];exact dv.trans seed.dvd⟩)

theorem aph_shift (D : Data n S) (seed : AphSeed n S t) (tp : 0<t)
    (qp : q.Prime) (eq : 2^t+1=3*q) :
    q∈forest (ordinary n S) (2^padicValNat 2 n+1) ∧ q+1∣2*n := by
  have hit : q∣2^t+1 := by rw [eq];exact dvd_mul_left _ _
  obtain ⟨qm,q2,qs⟩ := mem_filter.mp (aph_ordinary D tp seed.dvd seed.clean qp hit)
  have h := shift D qm
  rw [simple D qp q2 (Nat.dvd_of_mem_primeFactors qm) qs,pow_one,Nat.add_comm 1] at h
  exact ⟨seed.inside q qp hit,h⟩

#print axioms aph_ordinary
#print axioms aph_initial
#print axioms aph_restrict
#print axioms aph_squarefree
#print axioms aph_shift

end FiveSeedForest
