import Ternary764Order
import Mathlib.Data.Nat.Squarefree
open Finset
namespace Ternary764

structure Completion (B k : ℕ) (S : Finset ℕ) : Prop where
  primes : ∀ q ∈ S, q.Prime ∧ 3 < q
  divides : B * (3^764+1) * (∏ q ∈ S, (q+1)) ∣ 2^k * 3^764 * ∏ q ∈ S, q

variable {B k : ℕ} {S : Finset ℕ}
private theorem cop {r : ℕ} (pr : r.Prime) (big : 3<r) :
    r.Coprime (2^k*3^764) := by
  apply Nat.Coprime.mul_right
  · exact (pr.coprime_iff_not_dvd.mpr (fun dv => (not_le_of_gt (show 2<r by omega)) (Nat.le_of_dvd (by decide) dv))).pow_right _
  · exact (pr.coprime_iff_not_dvd.mpr (fun dv => (not_le_of_gt big) (Nat.le_of_dvd (by decide) dv))).pow_right _

theorem member (H : Completion B k S) {r : ℕ} (pr : r.Prime) (big : 3<r)
    (dv : r∣B*(3^764+1)*∏q∈S,(q+1)) : r∈S := by
  have divs := (cop (k:=k) pr big).dvd_of_dvd_mul_left (dv.trans H.divides)
  obtain ⟨s,sm,ds⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp divs
  exact ((Nat.prime_dvd_prime_iff_eq pr (H.primes s sm).1).mp ds) ▸ sm

theorem no_square (H : Completion B k S) {r : ℕ} (pr : r.Prime) (big : 3<r) :
    ¬ r*r∣B*(3^764+1)*∏q∈S,(q+1) := by
  intro dv
  have sq : Squarefree (∏q∈S,q) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p pm q qm ne
      exact Nat.coprime_iff_isRelPrime.mp ((H.primes p pm).1.coprime_iff_not_dvd.mpr
        (fun d => ne ((Nat.prime_dvd_prime_iff_eq (H.primes p pm).1 (H.primes q qm).1).mp d)))
    · exact fun p pm => (H.primes p pm).1.squarefree
  exact Nat.squarefree_iff_prime_squarefree.mp sq r pr
    (((cop (k:=k) pr big).mul_left (cop pr big)).dvd_of_dvd_mul_left (dv.trans H.divides))

theorem seed_member (H : Completion B k S) {q : ℕ} (qp : q.Prime) (qb : 3<q)
    (d : q∣3^764+1) : q∈S := member H qp qb ((d.trans (dvd_mul_left ..)).trans (dvd_mul_right ..))

theorem binary_member (H : Completion B k S) {q : ℕ} (qp : q.Prime) (qb : 3<q)
    (d : q∣B) : q∈S := member H qp qb ((d.trans (dvd_mul_right ..)).trans (dvd_mul_right ..))

theorem child_member (H : Completion B k S) {q r : ℕ} (qm : q∈S) (rp : r.Prime)
    (big : 3<r) (dv : r∣q+1) : r∈S :=
  member H rp big ((dv.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) qm)).trans (dvd_mul_left ..))

theorem child_not_seed (H : Completion B k S) {q r : ℕ} (qm : q∈S) (rp : r.Prime)
    (big : 3<r) (dv : r∣q+1) : ¬r∣3^764+1 := by
  intro bad
  exact no_square H rp big (Nat.mul_dvd_mul (bad.trans (dvd_mul_left ..))
    (dv.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) qm)))

theorem child_unique (H : Completion B k S) {u v r : ℕ} (um : u∈S) (vm : v∈S)
    (rp : r.Prime) (big : 3<r) (du : r∣u+1) (dv : r∣v+1) : u=v := by
  by_contra ne
  have sub : {u,v}⊆S := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  have prod := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x+1) sub
  simp [ne] at prod
  exact no_square H rp big (((Nat.mul_dvd_mul du dv).trans prod).trans (dvd_mul_left ..))

theorem seed_div {q : ℕ} (qc : q∣cofactor) : q∣3^764+1 := by
  rw [seed_eq];exact qc.trans (dvd_mul_left ..)

end Ternary764
