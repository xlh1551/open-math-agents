import AstrantiaRatio

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {p q r s z a b j k : ℕ} {S T U D : Finset ℕ}

structure AstFree (U : Finset ℕ) : Prop where
  spec : ∀ r∈U,7≤r ∧ r.Prime ∧ r%3=1
  div : ∃ j : ℕ,shiftProduct U∣2^j*(∏ r∈U,r)

theorem ast_free (m : T∈ascCandidates S p) (rm : r∈T) (rd : r∣arnU p)
    (zd : z∣r+1) (pay : ascPay S T=2^(charge T 2)*z) : AstFree (T.erase r) := by
  constructor
  · intro q qm
    obtain ⟨⟨lo,_⟩,qp,res,_⟩ := asc_pool.mp ((asc_mem.mp m).1 (mem_of_mem_erase qm))
    exact ⟨lo,qp,res⟩
  have eq := asc_balance m
  have rp := (asc_pool.mp ((asc_mem.mp m).1 rm)).2.1
  have zp := Nat.pos_of_dvd_of_pos zd (Nat.succ_pos r)
  have mul : shiftProduct T=(r+1)*shiftProduct (T.erase r) :=
    (mul_prod_erase T (fun x : ℕ => x+1) rm).symm
  rw [pay,mul,←mul_prod_erase T (fun x : ℕ => x) rm] at eq
  refine ⟨charge T 2,Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos rp.pos zp) ?_⟩
  calc
    (r*z)*shiftProduct (T.erase r) ∣ arnU p*((r+1)*shiftProduct (T.erase r)) :=
      by rw [mul_assoc];exact mul_dvd_mul rd (mul_dvd_mul zd dvd_rfl)
    _ = _ := eq.trans (by ring)

theorem ast_short (dv : a∣2^j*b) (pos : 0<a) (le : a≤2^k) : a∣2^k*b := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e pp hit
  by_cases eq : p=2
  · subst p
    have h := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((Nat.le_of_dvd pos hit).trans le)
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 h) _
  have co := ((Nat.coprime_two_right.mpr (pp.odd_of_ne_two eq)).pow_left e).pow_right j
  exact dvd_mul_of_dvd_right (co.dvd_of_dvd_mul_left (hit.trans dv)) _

theorem ast_child (free : AstFree U) (qm : q∈U) (rp : r.Prime) (ne : r≠2)
    (dv : r∣q+1) : r∈U := by
  obtain ⟨j,h⟩ := free.div
  have hit : r∣shiftProduct U := dv.trans (dvd_prod_of_mem (fun i : ℕ => i+1) qm)
  have co := (Nat.coprime_two_right.mpr (rp.odd_of_ne_two ne)).pow_right j
  obtain ⟨s,sm,sd⟩ := rp.prime.exists_mem_finset_dvd (co.dvd_of_dvd_mul_left (hit.trans h))
  have eq := (Nat.prime_dvd_prime_iff_eq rp (free.spec s sm).2.1).mp sd
  exact eq.symm ▸ sm

theorem ast_unique (free : AstFree U) (qm : q∈U) (sm : s∈U) (rm : r∈U)
    (d : r∣q+1) (e : r∣s+1) : q=s := by
  by_contra ne
  have sub : ({q,s} : Finset ℕ)⊆U := insert_subset qm (singleton_subset_iff.mpr sm)
  have dv : r*r∣shiftProduct U := by
    apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (fun i : ℕ => i+1) sub)
    rw [prod_insert (by simpa using ne : q∉({s} : Finset ℕ)),prod_singleton]
    exact mul_dvd_mul d e
  obtain ⟨j,h⟩ := free.div
  obtain ⟨big,rp,_⟩ := free.spec r rm
  have co := ((Nat.coprime_two_right.mpr (rp.odd_of_ne_two (by omega))).pow_left 2).pow_right j
  have square : r^2∣∏ x∈U,x := co.dvd_of_dvd_mul_left (by rw [sq];exact dv.trans h)
  rw [sq,←mul_prod_erase U (fun x : ℕ => x) rm] at square
  obtain ⟨x,xm,xd⟩ := rp.prime.exists_mem_finset_dvd (Nat.dvd_of_mul_dvd_mul_left rp.pos square)
  obtain ⟨xn,xu⟩ := mem_erase.mp xm
  exact xn ((Nat.prime_dvd_prime_iff_eq rp (free.spec x xu).2.1).mp xd).symm

#print axioms ast_free
#print axioms ast_short
#print axioms ast_child
#print axioms ast_unique

end FiveSeedForest
