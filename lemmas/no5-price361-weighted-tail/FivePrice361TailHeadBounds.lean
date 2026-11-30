import FiveSourceWeightedSmallCut
import FiveBinaryVertexFactor

namespace FiveSeedForest
open FiveNoFive FiveSuccessorCatalog FermatSquarefree Finset
set_option maxHeartbeats 2600000

def price361TailHeads : Finset ℕ := {11551,15493,131071}

def price361HeadFloor (q : ℕ) : ℕ :=
  if q=11551 then 23656447 else if q=15493 then 1983103 else 4194271

private theorem composite_from_factor {r p : ℕ} (lo : 1<p) (hi : p<r) (dv : p∣r) :
    ¬r.Prime := by
  intro pr
  rcases (Nat.dvd_prime pr).mp dv with eq|eq <;> omega

private theorem candidate_head_floor {r q k : ℕ} (qm : q∈price361TailHeads)
    (pos : 131072≤r) (res : r%6=1) (rp : r.Prime) (eq : r+1=2^k*q) :
    price361HeadFloor q≤r := by
  by_contra! hi
  have high : r<23656447 := by
    have bound : ∀q∈price361TailHeads,price361HeadFloor q≤23656447 := by decide +kernel
    exact hi.trans_le (bound q qm)
  have kBound : k<25 := by
    have pv := Nat.le_of_dvd (Nat.succ_pos r)
      (show 2^k∣r+1 from ⟨q,eq⟩)
    by_contra! large
    have low := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) large).trans pv
    omega
  have table : ∀j : Fin 25, ∀u∈price361TailHeads,
      let m:=2^j.val*u-1
      131072≤m → m%6=1 → m<price361HeadFloor u →
      m=369631 ∨ m=1478527 ∨ m=5914111 ∨ m=495775 ∨ m=262141 ∨ m=1048567 := by decide +kernel
  have he : 2^k*q-1=r := by omega
  have test : 131072≤r → r%6=1 → r<price361HeadFloor q →
      r=369631 ∨ r=1478527 ∨ r=5914111 ∨ r=495775 ∨ r=262141 ∨ r=1048567 := by
    simpa only [he] using table ⟨k,kBound⟩ q qm
  rcases test pos res hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact composite_from_factor (p:=17) (by decide) (by decide) (by decide) rp
  · exact composite_from_factor (p:=149) (by decide) (by decide) (by decide) rp
  · exact composite_from_factor (p:=7) (by decide) (by decide) (by decide) rp
  · exact composite_from_factor (p:=5) (by decide) (by decide) (by decide) rp
  · exact composite_from_factor (p:=11) (by decide) (by decide) (by decide) rp
  · exact composite_from_factor (p:=13) (by decide) (by decide) (by decide) rp

/-- A terminal supplier with zero remaining odd cost and these available
small children meets the corresponding lower bound for each child it supplies. -/
theorem price361_pure_head_floor {n r q : ℕ} {S : Finset ℕ} (D : Data n S)
    (ro : r∈ordinary n S) (rlo : 131072≤r)
    (zero : oddCost S {r}=0) (qIn : q∈ordinaryChildren n S r)
    (kids : ordinaryChildren n S r⊆price361TailHeads) :
    price361HeadFloor q≤r := by
  classical
  by_contra! hi
  have qm := kids qIn
  have high : r<23656447 := by
    have bound : ∀q∈price361TailHeads,price361HeadFloor q≤23656447 := by decide +kernel
    exact hi.trans_le (bound q qm)
  obtain ⟨rn,r2,rs⟩:=mem_filter.mp ro
  have rp:=Nat.prime_of_mem_primeFactors rn
  have res3:=D.simpleResidue r rn r2 (simple D rp r2 (Nat.dvd_of_mem_primeFactors rn) rs)
  have r3 : r≠3 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 3<131072) rlo)
  have mod3 : r%3≠0 := fun h => r3 (((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) rp).mp (Nat.dvd_of_mod_eq_zero h)).symm)
  have odd := Nat.odd_iff.mp (rp.odd_of_ne_two r2)
  have rres : r%6=1 := by omega
  let C:=ordinaryChildren n S r
  have sole : C={q} := by
    apply subset_antisymm _ (singleton_subset_iff.mpr qIn)
    intro z zIn
    rw [mem_singleton]
    by_contra ne
    have bound : ∀z∈price361TailHeads,∀q∈price361TailHeads,z≠q →
        23656447<z*q ∧ Nat.Coprime z q := by decide +kernel
    obtain ⟨large,cop⟩:=bound z (kids zIn) q qm ne
    have dv := cop.mul_dvd_of_dvd_of_dvd (mem_filter.mp zIn).2 (mem_filter.mp qIn).2
    have small := Nat.le_of_dvd (Nat.succ_pos r) dv
    omega
  have free : oddPrice S {r}=1 := by
    simpa only [priceWords,mem_singleton] using price_in_words D (show oddCost S {r}≤0 from zero.le)
  have identity := vertex_factor D ro
  change r+1=2^((r+1).factorization 2)*oddPrice S {r}*(∏v∈C,v) at identity
  rw [sole,prod_singleton,free,mul_one] at identity
  exact (not_lt_of_ge (candidate_head_floor qm rlo rres rp identity)) hi

end FiveSeedForest

#print axioms FiveSeedForest.price361_pure_head_floor
