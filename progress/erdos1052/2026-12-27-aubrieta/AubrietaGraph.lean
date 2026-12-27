import AstrantiaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {p q r s : ℕ} {S T W U : Finset ℕ}

def aubSmall (T : Finset ℕ) (b : ℕ) := T.filter fun q => q<2^b

def aubLoss (S T D : Finset ℕ) (b : ℕ) : ℚ :=
  2*((((astHeads D).card+(oddCost S T-oddCost S D) : ℕ):ℚ)/(2^b+1)+1/(3*2^b))

theorem aub_spec (m : T∈ascCandidates S p) (rm : r∈T) :
    7≤r ∧ r.Prime ∧ r%3=1 ∧ r∉insert 2 S := by
  obtain ⟨⟨lo,_⟩,rp,res,out⟩ := asc_pool.mp ((asc_mem.mp m).1 rm)
  exact ⟨lo,rp,res,fun h => (mem_insert.mp h).elim (by omega) out⟩

theorem aub_pay (m : T∈ascCandidates S p) (rm : r∈T) :
    Nat.Coprime r (ascPay S T) := by
  obtain ⟨_,rp,_,out⟩ := aub_spec m rm
  apply rp.coprime_iff_not_dvd.mpr
  intro dv
  unfold ascPay at dv
  obtain ⟨s,sm,hit⟩ := rp.prime.exists_mem_finset_dvd dv
  have eq := (Nat.prime_dvd_prime_iff_eq rp (asc_base (asc_mem.mp m).2.1 sm)).mp
    (rp.dvd_of_dvd_pow hit)
  exact out (eq.symm ▸ sm)

theorem aub_unique (m : T∈ascCandidates S p) (qm : q∈T) (sm : s∈T) (rm : r∈T)
    (d : r∣q+1) (e : r∣s+1) : q=s := by
  by_contra ne
  have sub : ({q,s} : Finset ℕ)⊆T := insert_subset qm (singleton_subset_iff.mpr sm)
  have dv : r*r∣shiftProduct T := by
    apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (fun i : ℕ => i+1) sub)
    rw [prod_insert (by simpa using ne : q∉({s} : Finset ℕ)),prod_singleton]
    exact mul_dvd_mul d e
  have hit : r^2∣arnU p*shiftProduct T := by rw [sq];exact dvd_mul_of_dvd_right dv _
  rw [asc_balance m] at hit
  have rp := (aub_spec m rm).2.1
  have twice := ((aub_pay m rm).pow_left 2).dvd_of_dvd_mul_left hit
  rw [sq,←mul_prod_erase T (fun x : ℕ => x) rm] at twice
  obtain ⟨x,xm,xd⟩ := rp.prime.exists_mem_finset_dvd (Nat.dvd_of_mul_dvd_mul_left rp.pos twice)
  obtain ⟨xn,xu⟩ := mem_erase.mp xm
  exact xn ((Nat.prime_dvd_prime_iff_eq rp (aub_spec m xu).2.1).mp xd).symm

theorem aub_unused (m : T∈ascCandidates S p) (sub : U⊆T) (rm : r∈T) (out : r∉U)
    (qm : q∈T) (dv : q∣r+1) : ¬q∣shiftProduct U := by
  intro hit
  have qp := (aub_spec m qm).2.1
  obtain ⟨s,sm,sd⟩ :=
    qp.prime.exists_mem_finset_dvd (show q∣∏ i∈U,(i+1) from hit)
  exact out ((aub_unique m (sub sm) rm qm sd dv) ▸ sm)

theorem aub_child (m : T∈ascCandidates S p) (qm : q∈T) (zero : oddCost S {q}=0)
    (rp : r.Prime) (ne : r≠2) (dv : r∣q+1) : r∈T := by
  have out : r∉insert 2 S := by
    intro hit
    have rm := (mem_insert.mp hit).resolve_left ne
    have pos : 0<oddCost S {q} := by
      apply lt_of_lt_of_le _ (single_le_sum (f:=charge {q}) (fun _ _ => Nat.zero_le _) rm)
      rw [singleton_charge]
      exact rp.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
    omega
  exact asc_closed m rp out (dvd_mul_of_dvd_right
    (dv.trans (dvd_prod_of_mem (fun i : ℕ => i+1) qm)) _)

#print axioms aub_spec
#print axioms aub_pay
#print axioms aub_unique
#print axioms aub_unused
#print axioms aub_child

end FiveSeedForest
