import Ternary764Support
import Ternary764Distinct
import Ternary764Smooth
open Finset
namespace Ternary764

theorem large_child_of_checks (all_child_chunks : ∀ i<96, childChunk i=true) {B k : ℕ} {S : Finset ℕ} (H : Completion B k S)
    {q : ℕ} (qp : q.Prime) (qc : q∣cofactor) :
    ∃ r ∈ S, r.Prime ∧ 31<r ∧ r∣q+1 ∧ ¬r∣3^764+1 := by
  have qb := prime_gap qp qc
  have qm := seed_member H qp (by omega) (seed_div qc)
  obtain ⟨u,hu⟩ := progression qp qc
  let x := (q+1)/2
  let j := x.factorization 3
  let h := ordCompl[3] x
  have xp : 0<x := by dsimp [x];omega
  have hp : 0<h := Nat.ordCompl_pos 3 xp.ne'
  have hd : h∣x := Nat.ordCompl_dvd x 3
  have xq : 2*x=q+1 := by dsimp [x];omega
  have xdiv : x∣q+1 := xq ▸ dvd_mul_left .. 
  have h3 : ¬3∣h := Nat.not_dvd_ordCompl Nat.prime_three xp.ne'
  have h2 : ¬2∣h := fun dv => (show ¬2∣x by dsimp [x];omega) (dv.trans hd)
  have eq : 3^j*h=x := Nat.ordProj_mul_ordCompl_eq_self x 3
  have sq : Squarefree h := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r rp dd
    have dr := (dvd_mul_right r r).trans dd
    have nr2 : r≠2 := fun e => h2 (e ▸ dr)
    have nr3 : r≠3 := fun e => h3 (e ▸ dr)
    have rbig := rp.two_le
    exact no_square H rp (by omega) ((((dd.trans hd).trans xdiv).trans
      (Finset.dvd_prod_of_mem (fun a : ℕ => a+1) qm)).trans (dvd_mul_left ..))
  have exists_big : ∃ r∈h.primeFactors, 31<r := by
    by_contra! no
    have sub : h.primeFactors⊆small := by
      intro r rm
      obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp rm
      have bound := no r rm
      have finite : ∀ a<32, Nat.Prime a → a≠2 → a≠3 → a∈small := by decide +kernel
      exact finite r (by omega) rp (fun e => h2 (e ▸ rd)) (fun e => h3 (e ▸ rd))
    have hw : h∈weights := Nat.prod_primeFactors_of_squarefree sq ▸ weight_of_subset little h.primeFactors sub
    have jq : 3^j≤x := eq ▸ Nat.le_mul_of_pos_right _ hp
    have qmax := Nat.le_of_dvd (show 0<cofactor by have := big;omega) qc
    have limit : j<765 := by
      by_contra! bad
      have left := Nat.pow_le_pow_right (by decide : 0<3) bad
      have right : cofactor<3^765 := by decide +kernel
      omega
    apply checked_candidate (all_child_chunks (j/8) (by omega)) hw qb (by omega) qc
    rw [←xq,←eq];ring
  obtain ⟨r,rm,rb⟩ := exists_big
  obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp rm
  have dv := (rd.trans hd).trans xdiv
  exact ⟨r,child_member H qm rp (by omega) dv,rp,rb,dv,child_not_seed H qm rp (by omega) dv⟩

theorem two_families_of_checks (all_child_chunks : ∀ i<96, childChunk i=true) {B k : ℕ} {S : Finset ℕ} (H : Completion B k S) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, ∃ s ∈ S,
      p≠q ∧ r≠s ∧ 100000000<p ∧ 100000000<q ∧ 31<r ∧ 31<s ∧
      p∣cofactor ∧ q∣cofactor ∧ r∣p+1 ∧ s∣q+1 ∧ ¬r∣3^764+1 ∧ ¬s∣3^764+1 := by
  obtain ⟨p,q,ne,pp,qp,pb,qb,pc,qc,_,_⟩ := distinct_large_factors
  have pm := seed_member H pp (by omega) (seed_div pc)
  have qm := seed_member H qp (by omega) (seed_div qc)
  obtain ⟨r,rm,rp,rb,rd,rn⟩ := large_child_of_checks all_child_chunks H pp pc
  obtain ⟨s,sm,_,sb,sd,sn⟩ := large_child_of_checks all_child_chunks H qp qc
  have rs : r≠s := fun e => ne (child_unique H pm qm rp (by omega) rd (e ▸ sd))
  exact ⟨p,pm,q,qm,r,rm,s,sm,ne,rs,pb,qb,rb,sb,pc,qc,rd,sd,rn,sn⟩
end Ternary764
