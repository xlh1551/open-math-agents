import AphelandraStrip

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n t f q : ℕ} {S : Finset ℕ}

-- BirchBelow's distinguished-base check uses only the residue and 5∤f.
theorem aph_clean (D : Data n S) (res : f%6=1) (no : ¬5∣f) :
    ∀ r∈S,¬r∣2^f+1 := by
  intro r rm hit
  have idx := index_order (Nat.odd_iff.mpr (show f%2=1 by omega)) hit
  have alt : r=11 ∨ r=17 ∨ r=19 ∨ r=41 ∨ r=53 ∨ r=79 := by
    rcases D.shape with h|h <;> rw [h] at rm <;> simp only [mem_insert,mem_singleton] at rm <;> omega
  rcases alt with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | rw [order_11] at idx | rw [order_17] at idx | rw [order_19] at idx |
    rw [order_41] at idx | rw [order_53] at idx | rw [order_79] at idx
  all_goals omega

-- A single factor three is supplied at the original root. Every other
-- factor of the smaller seed comes from the successor q+1.
theorem aph_reach (D : Data n S) (seed : AphSeed n S t) (tp : 0<t)
    (qp : q.Prime) (eq : 2^t+1=3*q) (split : t=5*f+2) (res : f%6=1)
    (no : ¬5∣f) : AphSeed n S f := by
  obtain ⟨qm,shifted⟩ := aph_shift D seed tp qp eq
  have clean := aph_clean D res no
  have odd : Odd f := Nat.odd_iff.mpr (by omega)
  have ob : Odd (5*f) := Nat.odd_iff.mpr (by omega)
  have three : 3∣2^f+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨u,hu⟩ := three
  have child := aph_child eq split ob (dvd_mul_left f 5)
  rw [hu] at child
  have uq := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) child
  have co2 : Nat.Coprime u 2 := by
    apply Nat.coprime_two_right.mpr
    have := dvd_pow_self 2 (show f≠0 by omega)
    exact Nat.odd_iff.mpr (by omega)
  have un := co2.dvd_of_dvd_mul_left (uq.trans shifted)
  have qo := (mem_filter.mp qm).1
  obtain ⟨pm,q2,qs⟩ := mem_filter.mp qo
  have qres := D.simpleResidue q pm q2 (simple D qp q2 (Nat.dvd_of_mem_primeFactors pm) qs)
  have co3 : Nat.Coprime 3 u := Nat.prime_three.coprime_iff_not_dvd.mpr
    (fun h => (show ¬3∣q+1 by omega) (h.trans uq))
  have oe : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by have := D.residue;omega)
  have root : 3∣2^padicValNat 2 n+1 := by
    simpa only [one_pow] using oe.nat_add_dvd_pow_add_pow 2 1
  have div : 2^f+1∣n := by
    rw [hu]
    exact co3.mul_dvd_of_dvd_of_dvd (root.trans (aph_initial D).dvd) un
  refine ⟨div,clean,?_⟩
  intro r rp hit
  by_cases same : r=3
  · subst r
    exact (aph_initial D).inside 3 rp root
  have rm := aph_ordinary D (by omega : 0<f) div clean rp hit
  rw [hu] at hit
  have ru := (rp.dvd_mul.mp hit).resolve_left
    (fun h => same ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp h))
  obtain ⟨_,k,km,kd,path⟩ := mem_filter.mp qm
  exact mem_filter.mpr ⟨rm,k,km,kd,path.tail ⟨qo,rm,ru.trans uq⟩⟩

#print axioms aph_clean
#print axioms aph_reach

end FiveSeedForest
