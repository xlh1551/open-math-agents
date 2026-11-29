import Ternary764Support
import Mathlib.Data.Nat.GCD.BigOperators
open Finset
namespace Ternary764

def halves (R : Finset ℕ) := ∏ q∈R,(q+1)/2
def children (R : Finset ℕ) := (ordCompl[3] (halves R)).primeFactors

private lemma product_dvd {B k : ℕ} {S R : Finset ℕ} (H : Completion B k S)
    (sub : R⊆S) : halves R∣ B*(3^764+1)*∏q∈S,(q+1) := by
  have hq : ∀ q∈R, (q+1)/2∣q+1 := by
    intro q qm
    have o := (H.primes q (sub qm)).1.odd_of_ne_two (by have := (H.primes q (sub qm)).2;omega)
    exact Nat.div_dvd_of_dvd (by have := Nat.odd_iff.mp o;omega)
  exact ((Finset.prod_dvd_prod_of_dvd _ _ hq).trans (Finset.prod_dvd_prod_of_subset _ _ _ sub)).trans (dvd_mul_left ..)

private lemma halves_pos {B k : ℕ} {S R : Finset ℕ} (H : Completion B k S)
    (sub : R⊆S) : 0<halves R :=
  Finset.prod_pos fun q qm => by have := (H.primes q (sub qm)).2;omega

private lemma halves_odd {R : Finset ℕ} (one : ∀q∈R, q%4=1) : ¬2∣halves R := by
  intro d
  obtain ⟨q,qm,dq⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp d
  have := one q qm
  change 2∣(q+1)/2 at dq
  omega

theorem child_edge {B k : ℕ} {S R : Finset ℕ} (H : Completion B k S) (sub : R⊆S)
    (one : ∀q∈R,q%4=1) {r : ℕ} (rm : r∈children R) :
    r.Prime ∧ 3<r ∧ r∈S ∧ ∃ q∈R,r∣q+1 := by
  obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp rm
  have dv := rd.trans (Nat.ordCompl_dvd (halves R) 3)
  have r2 : r≠2 := fun eq => halves_odd one (eq ▸ dv)
  have r3 : r≠3 := fun eq => Nat.not_dvd_ordCompl Nat.prime_three (halves_pos H sub).ne' (eq ▸ rd)
  have rb : 3<r := by have := rp.two_le;omega
  obtain ⟨q,qm,ds⟩ := (Prime.dvd_finsetProd_iff rp.prime _).mp dv
  have ds' : r∣q+1 := ds.trans (Nat.div_dvd_of_dvd (show 2∣q+1 by have := one q qm;omega))
  exact ⟨rp,rb,child_member H (sub qm) rp rb ds',q,qm,ds'⟩

theorem halves_le_children {B k : ℕ} {S R : Finset ℕ} (H : Completion B k S) (sub : R⊆S)
    (one : ∀q∈R,q%4=1) : halves R≤3^764*∏r∈children R,r := by
  let N := halves R
  let D := ordCompl[3] N
  have pos : 0<N := halves_pos H sub
  have dv := product_dvd H sub
  have dd : D∣N := Nat.ordCompl_dvd N 3
  have sq : Squarefree D := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r rp rr
    have rd := (dvd_mul_right r r).trans rr
    have r2 : r≠2 := fun eq => halves_odd one (eq ▸ rd.trans dd)
    have no3 : ¬3∣D := Nat.not_dvd_ordCompl Nat.prime_three pos.ne'
    have r3 : r≠3 := fun eq => no3 (eq ▸ rd)
    exact no_square H rp (by have := rp.two_le;omega) ((rr.trans dd).trans dv)
  have three : (3:ℕ).Coprime (∏q∈S,q) := Nat.coprime_prod_right_iff.mpr fun q qm =>
    Nat.prime_three.coprime_iff_not_dvd.mpr (fun di => (show q≠3 by have := (H.primes q qm).2;omega)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (H.primes q qm).1).mp di).symm)
  have powdv := (Nat.ordProj_dvd N 3).trans (dv.trans H.divides)
  have stage := (three.pow_left (N.factorization 3)).dvd_of_dvd_mul_right powdv
  have bound := ((show Nat.Coprime 3 2 by decide).pow_left (N.factorization 3) |>.pow_right k).dvd_of_dvd_mul_left stage
  have eq := Nat.ordProj_mul_ordCompl_eq_self N 3
  change 3^N.factorization 3*D=N at eq
  change N ≤ 3^764 * ∏r∈D.primeFactors,r
  rw [Nat.prod_primeFactors_of_squarefree sq,←eq]
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (by positivity) bound)

private theorem one_factor {b q : ℕ} (qb : 2^b≤q) (odd : q%4=1) :
    q^(b-1) ≤ ((q+1)/2)^b := by
  cases b with
  | zero => simp
  | succ b =>
    simp only [Nat.add_one_sub_one]
    have cmp := Nat.mul_le_mul_right (q^b) qb
    have bigger := Nat.pow_le_pow_left (show q≤2*((q+1)/2) by omega) (b+1)
    rw [Nat.mul_comm q (q^b),←pow_succ] at cmp
    rw [mul_pow] at bigger
    exact Nat.le_of_mul_le_mul_left (cmp.trans bigger) (by positivity)

theorem descendant_product {B k b : ℕ} {S R : Finset ℕ} (H : Completion B k S)
    (sub : R⊆S) (one : ∀q∈R,q%4=1) (big : ∀q∈R,2^b≤q) :
    (∏q∈R,q)^(b-1) ≤ (3^764*∏r∈children R,r)^b := by
  have point := Finset.prod_le_prod' (s:=R) (fun q qm => one_factor (big q qm) (one q qm))
  simp only [Finset.prod_pow] at point
  exact point.trans (Nat.pow_le_pow_left (halves_le_children H sub one) b)
end Ternary764
