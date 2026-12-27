import AngelicaBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {R r J p E : ℕ} {z : ℕ×ℕ}

theorem agl_large (rp : 0<r) (ep : 0<E) (lg : Nat.log 2 E≤131*r)
    {A : Finset ℕ} (sub : A⊆E.primeFactors) (size : ∀ p∈A,2^(2*r)≤p) : A.card ≤ 65 := by
  have div := prod_dvd_prod_of_subset A E.primeFactors (fun p => p) sub
  have lower : 2^(2*r*A.card) ≤ E := calc
    _ = ∏ _p∈A,2^(2*r) := by rw [prod_const,pow_mul]
    _ ≤ ∏ p∈A,p := prod_le_prod' size
    _ ≤ E := Nat.le_of_dvd ep (div.trans (Nat.prod_primeFactors_dvd E))
  have bound := (Nat.le_log_of_pow_le Nat.one_lt_two lower).trans lg
  by_contra! bad
  have h := Nat.mul_le_mul_left (2*r) (show 66≤A.card from bad)
  omega

theorem agl_event (rp : 0<R) (hz : z∈alcPairs (2*R) 0 0 J)
    (pp : p.Prime) (dv : p∣alcNorm (2*R) 0 0 z) :
    1 ≤ anmZ (16*R) z.2 p z.1 := by
  have rep := alc_wire (by omega : 0<2*R) hz rfl
  obtain ⟨t,ht,h⟩ := ang_event rep pp dv
  rw [show alcU (2*R) 0 z.1=16*R*z.1 by unfold alcU;ring,
    show alcV (2*R) 0 z.2=16*R*z.2+1 by unfold alcV;ring] at h
  exact anm_success ht h

theorem agl_small (rp : 0<R) (hz : z∈aglSet R r J) (eq : alcNorm (2*R) 0 0 z=E) :
    128*(E.primeFactors ∩ andmSet (16*R) r).card ≤ 95*Nat.log 2 r := by
  let S := andmSet (16*R) r
  let A := E.primeFactors ∩ S
  have pair := amb_sub R r J (agl_sub R r J hz)
  have fine := anm_light (mem_filter.mp pair).1 (mem_sdiff.mp hz).2
  have count : (A.card:ℚ) ≤ 95*(Nat.log 2 r:ℚ)/128 := calc
    _ = ∑ _p∈A,(1:ℚ) := by simp
    _ ≤ ∑ p∈A,anmZ (16*R) z.2 p z.1 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp (mem_inter.mp hp).1
      rw [←eq] at dv
      exact agl_event rp pair pp dv
    _ ≤ ∑ p∈S,anmZ (16*R) z.2 p z.1 := by
      apply sum_le_sum_of_subset_of_nonneg inter_subset_right
      intro p hp _
      exact (anm_range (andm_mem.mp hp).1.1).1
    _ ≤ _ := fine
  have res : 128*(A.card:ℚ) ≤ 95*(Nat.log 2 r:ℚ) := by linarith only [count]
  exact_mod_cast res

theorem agl_divisors (rp : 0<R)
    (period : ∀ p : ℕ,p.Prime → p≤8192 → p∣2*R)
    (large : 2^21≤Nat.log 2 r) (hz : z∈aglSet R r J)
    (eq : alcNorm (2*R) 0 0 z=E) (lg : Nat.log 2 E≤131*r) :
    E.primeFactors.card ≤ 3*Nat.log 2 r/4 := by
  let S := andmSet (16*R) r
  have rpos : 0<r := by
    by_contra! h
    have zero : r=0 := by omega
    simp [zero] at large
  have pair := amb_sub R r J (agl_sub R r J hz)
  have eligible := (allm_good (by decide : 16≤8192) (dvd_mul_right 2 R) period pair).2.2
  rw [eq] at eligible
  have ep := (allm_size (by omega : 0<2*R) pair).1
  rw [eq] at ep
  have size : ∀ p∈E.primeFactors \ S,2^(2*r)≤p := by
    intro p hp
    obtain ⟨pe,out⟩ := mem_sdiff.mp hp
    obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp pe
    have bound := (eligible p pp dv).1
    have avoid : ¬p∣16*R := by
      intro d
      rw [show 16*R=8*(2*R) by ring] at d
      exact allm_avoid pp d z (eq.symm ▸ dv)
    by_contra! bad
    exact out (andm_mem.mpr ⟨⟨pp,bound.le,bad.le⟩,avoid⟩)
  have big := agl_large rpos (by omega : 0<E) lg sdiff_subset size
  have small := agl_small rp hz eq
  have total := card_sdiff_add_card_inter E.primeFactors S
  unfold S at big total
  omega

#print axioms agl_large
#print axioms agl_event
#print axioms agl_small
#print axioms agl_divisors

end FiveSeedForest
